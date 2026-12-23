import os
import tempfile
from pathlib import Path

import pytest

# Before `blade` is imported: a cache of this run's own, every licensed loop threaded, and the reproducible build, so
# values can be compared with `blade run`'s.
_cache = tempfile.TemporaryDirectory(prefix="blade-python-", ignore_cleanup_errors=True)
os.environ["BLADE_PYTHON_CACHE"] = _cache.name
os.environ["BLADE_OMP_MIN_LENGTH"] = "0"
os.environ["BLADE_BLAS"] = "off"

HERE = Path(__file__).parent


@pytest.fixture(scope="session")
def lib():
    import blade
    return blade.load(HERE / "boundary.blade")
