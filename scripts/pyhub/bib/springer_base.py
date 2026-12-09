"""Shared HTTP, SSL, and API-key resolution for Springer Nature API clients."""

from __future__ import annotations

import os
import ssl
import urllib.error
import urllib.request
from pathlib import Path

DEFAULT_TIMEOUT_SECONDS = 30

_CA_BUNDLE_CANDIDATES = (
    "/etc/ssl/cert.pem",
    "/usr/local/etc/openssl@3/cert.pem",
    "/opt/homebrew/etc/openssl@3/cert.pem",
    "/etc/pki/tls/certs/ca-bundle.crt",
    "/etc/ssl/certs/ca-certificates.crt",
)


class SpringerBaseError(RuntimeError):
    """Base error for Springer Nature API clients."""


def ssl_context() -> ssl.SSLContext:
    """Return an SSL context using system CA bundles if default paths are empty."""
    ctx = ssl.create_default_context()
    if ctx.cert_store_stats().get("x509_ca", 0) == 0:
        for candidate in _CA_BUNDLE_CANDIDATES:
            if os.path.isfile(candidate):
                ctx.load_verify_locations(cafile=candidate)
                break
    return ctx


def resolve_api_key(env_var: str, key_file: Path, error_cls: type[Exception] = SpringerBaseError) -> str:
    """Resolve an API key from environment variable or fallback key file."""
    val = os.environ.get(env_var, "").strip()
    if val:
        return val
    if key_file.is_file():
        val = key_file.read_text(encoding="utf-8").strip()
        if val:
            return val
    raise error_cls(
        f"Missing API key: set {env_var} or place it in {key_file}"
    )


def http_get_bytes(
    url: str,
    *,
    accept: str = "application/json",
    user_agent: str = "ProjectSteinGate/1.0",
    timeout: int = DEFAULT_TIMEOUT_SECONDS,
) -> tuple[int, bytes]:
    """Perform a GET request and return `(status_code, body_bytes)`.

    Raises `urllib.error.HTTPError` for non-2xx responses and
    `urllib.error.URLError` for transport failures.
    """
    req = urllib.request.Request(
        url,
        headers={
            "Accept": accept,
            "User-Agent": user_agent,
        },
        method="GET",
    )
    with urllib.request.urlopen(req, timeout=timeout, context=ssl_context()) as resp:
        return resp.status, resp.read()
