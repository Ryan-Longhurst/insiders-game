import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT), str(ROOT / "src"), str(ROOT / "scripts")]


@pytest.fixture
def load():
    """Read a fresh copy of a saved certificate, for example load("games", 3)."""
    def read(kind, m):
        return json.loads((ROOT / "certificates" / kind / f"m{m}.json").read_text(encoding="utf-8"))
    return read
