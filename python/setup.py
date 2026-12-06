import os
import shutil
from pathlib import Path
from setuptools import Extension, setup
from setuptools.command.build_py import build_py as _build_py

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent
C_BUILD_DIR = Path(os.environ.get("LEANALIGN_C_BUILD_DIR", str(REPO_ROOT / "c" / "build")))

LIBLEANALIGN_SO = C_BUILD_DIR / "libleanalign.so.0"
if not LIBLEANALIGN_SO.exists():
    raise RuntimeError(
        f"Missing shared library {LIBLEANALIGN_SO}. Build C library first (`make c-build`)."
    )


class BuildPyWithNativeLibs(_build_py):
    """Bundle standalone libleanalign.so.0 right next to _binding ($ORIGIN)."""

    def run(self) -> None:
        super().run()
        pkg_dir = Path(self.build_lib) / "leanalign"
        pkg_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(LIBLEANALIGN_SO, pkg_dir / "libleanalign.so.0")


ext_modules = [
    Extension(
        name="leanalign._binding",
        sources=["leanalign/_binding.c"],
        include_dirs=[str(REPO_ROOT / "c" / "include")],
        library_dirs=[str(C_BUILD_DIR)],
        libraries=["leanalign"],
        extra_compile_args=["-O3", "-Wall", "-Wextra", "-Werror"],
        # Only relative $ORIGIN RPATH; zero local host or ~/.elan paths embedded in binary.
        extra_link_args=["-Wl,-rpath,$ORIGIN"],
    )
]

setup(
    packages=["leanalign"],
    package_data={"leanalign": ["py.typed"]},
    ext_modules=ext_modules,
    cmdclass={"build_py": BuildPyWithNativeLibs},
)
