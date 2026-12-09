"""Unified Python switch-hub and shared library for Project SteinGate."""

from scripts.pyhub.registry import CommandSpec, REGISTRY, dispatch, get_command, list_commands

__all__ = ["CommandSpec", "REGISTRY", "dispatch", "get_command", "list_commands"]
