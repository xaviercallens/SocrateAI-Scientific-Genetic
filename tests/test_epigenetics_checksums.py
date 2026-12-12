"""The Lean sources in formal/Epigenetics are byte-identical to the checksums recorded when they were compiled."""
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent / "formal" / "Epigenetics"


def test_epigenetics_sources_unchanged():
    rows = [r.split("|") for r in (ROOT / "CHECKSUMS.psv").read_text(encoding="utf-8").splitlines()
            if r and not r.startswith("#") and not r.startswith("file|")]
    assert len(rows) == 7
    total = 0
    for name, sha, n in rows:
        src = (ROOT / name).read_bytes()
        assert hashlib.sha256(src).hexdigest() == sha, name
        text = src.decode("utf-8")
        assert sum(1 for line in text.splitlines() if line.startswith(("theorem ", "lemma "))) == int(n), name
        assert "sorry" not in text and "\naxiom " not in text, name
        total += int(n)
    assert total == 44
