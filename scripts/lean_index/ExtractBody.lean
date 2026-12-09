/-
# Lean API index extractor

This file is a template. `gen_imports.py` replaces `-- __STEINGATE_IMPORTS__` with one
`import SteinGate.*` line per module and writes the result to
`docs/lean_index/build/Extract.lean`, which is then elaborated with

    lake env lean --root . docs/lean_index/build/Extract.lean

The `run_cmd` block below runs after all imports are loaded. It writes five machine-readable
files into `LEAN_INDEX_OUT` (default `docs/lean_index/build`):

* `declarations.jsonl` — one record per public declaration
* `type_uses.tsv` — `declaration<TAB>constant` for constants in the declaration type
* `value_uses.tsv` — `declaration<TAB>constant` for constants in the declaration value/proof
* `modules.jsonl` — module names, direct imports and module docstrings
* `tactics.jsonl` — tactic documentation collected from the environment

The extractor is deliberately read-only with respect to `lean/`. It does not create an
aggregator file inside the library.
-/

import Mathlib
import Lake
-- __STEINGATE_IMPORTS__

set_option maxHeartbeats 0

open Lean Meta Elab Command

namespace LeanIndex

structure DeclRecord where
  name : String
  module : String
  kind : String
  signature : String
  doc : Option String
  line : Nat
  col : Nat
  end_line : Nat
  end_col : Nat
  is_simp : Bool
  is_instance : Bool
  is_deprecated : Bool
  is_unsafe : Bool
  is_partial : Bool
  is_axiom : Bool
  is_sorry : Bool
  deriving ToJson

structure ModuleRecord where
  name : String
  imports : Array String
  doc : String
  is_module : Bool
  deriving ToJson

structure TacticRecord where
  name : String
  user_name : String
  module : String
  tags : Array String
  doc : String
  extension_docs : Array String
  deriving ToJson

def writeJsonLine (h : IO.FS.Handle) (j : Json) : IO Unit :=
  h.putStrLn (Json.compress j)

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def moduleDocs (env : Environment) (module : Name) : String :=
  match getModuleDoc? env module with
  | none => ""
  | some docs => String.intercalate "\n\n" (docs.toList.map (·.doc))

def sourceRange? (env : Environment) (name : Name) : Option DeclarationRanges :=
  declRangeExt.find? (level := .server) env name

def extract (outDir : System.FilePath) (limit : Nat) (sampleRoot : Option String) : MetaM Unit := do
  let env ← getEnv
  let modules := env.header.moduleNames
  let moduleData := env.header.moduleData
  IO.FS.createDirAll outDir

  -- Module records.
  let moduleH ← IO.FS.Handle.mk (outDir / "modules.jsonl") .write
  for i in [:modules.size] do
    let name := modules[i]!
    let data := moduleData[i]!
    let imports := data.imports.map (fun imp => imp.module.toString) |>.toList
    writeJsonLine moduleH (toJson ({
      name := name.toString
      imports := imports.toArray
      doc := moduleDocs env name
      is_module := data.isModule
    } : ModuleRecord))
  moduleH.flush

  -- Tactic documentation. Collect it before opening the output handle.
  let tacticDocs ← Elab.Tactic.Doc.allTacticDocs
  let tacticH ← IO.FS.Handle.mk (outDir / "tactics.jsonl") .write
  for doc in tacticDocs do
    let module := (env.getModuleFor? doc.internalName).map Name.toString |>.getD ""
    writeJsonLine tacticH (toJson ({
      name := doc.internalName.toString
      user_name := doc.userName
      module := module
      tags := doc.tags.toList.map Name.toString |>.toArray
      doc := doc.docString.getD ""
      extension_docs := doc.extensionDocs
    } : TacticRecord))
  tacticH.flush

  -- Index the simp set once; membership checks below are then O(1).
  let simpSet : NameSet :=
    (← getSimpTheorems).lemmaNames.toList.foldl (init := {}) fun s origin =>
      match origin with
      | .decl n .. => s.insert n
      | _ => s
  let instanceSet := (instanceExtension.getState env).instanceNames

  let declH ← IO.FS.Handle.mk (outDir / "declarations.jsonl") .write
  let typeH ← IO.FS.Handle.mk (outDir / "type_uses.tsv") .write
  let valueH ← IO.FS.Handle.mk (outDir / "value_uses.tsv") .write
  let constants := env.constants.toList
  let mut written : Nat := 0
  for (name, info) in constants do
    if name.isInternal then
      continue
    let some moduleIdx := env.getModuleIdxFor? name | continue
    let moduleName := modules[moduleIdx]!
    if let some root := sampleRoot then
      if moduleName.getRoot.toString != root then
        continue
    if limit > 0 && written >= limit then
      break
    let signature ←
      try
        pure (Format.pretty (← ppExpr info.type))
      catch _ =>
        pure "<failed to pretty-print type>"
    let doc ←
      try
        findSimpleDocString? env name
      catch _ =>
        pure none
    let (line, col, endLine, endCol) :=
      match sourceRange? env name with
      | some ranges => (ranges.range.pos.line, ranges.range.pos.column,
                        ranges.range.endPos.line, ranges.range.endPos.column)
      | none => (0, 0, 0, 0)
    let typeUses := info.type.getUsedConstantsAsSet
    let valueUses :=
      match info.value? (allowOpaque := true) with
      | some value => value.getUsedConstantsAsSet
      | none => ({} : NameSet)
    let isSorry := typeUses.contains ``sorryAx || valueUses.contains ``sorryAx
    writeJsonLine declH (toJson ({
      name := name.toString
      module := moduleName.toString
      kind := kindOf info
      signature := signature
      doc := doc
      line := line
      col := col
      end_line := endLine
      end_col := endCol
      is_simp := simpSet.contains name
      is_instance := instanceSet.contains name
      is_deprecated := Lean.Linter.isDeprecated env name
      is_unsafe := info.isUnsafe
      is_partial := info.isPartial
      is_axiom := match info with | .axiomInfo _ => true | _ => false
      is_sorry := isSorry
    } : DeclRecord))
    for c in typeUses do
      typeH.putStrLn s!"{name}\t{c}"
    for c in valueUses do
      valueH.putStrLn s!"{name}\t{c}"
    written := written + 1
    if written % 50000 == 0 then
      IO.eprintln s!"index: {written} declarations written"
  declH.flush
  typeH.flush
  valueH.flush

end LeanIndex

open LeanIndex in
run_cmd do
  let outDir : System.FilePath := (← IO.getEnv "LEAN_INDEX_OUT").getD "docs/lean_index/build"
  let limit := ((← IO.getEnv "LEAN_INDEX_LIMIT").map (·.toNat?.getD 0)).getD 0
  let sampleRoot := ← IO.getEnv "LEAN_INDEX_SAMPLE_ROOT"
  let t0 ← IO.monoMsNow
  liftTermElabM <| LeanIndex.extract outDir limit sampleRoot
  let t1 ← IO.monoMsNow
  logInfo m!"lean_index: wrote extraction to {outDir} in {(t1 - t0) / 1000} s"
