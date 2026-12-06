import Lake
open System Lake DSL

package leanalign where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]
  moreLeancArgs := #["-O3"]

target cprim_ws.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "leanalign_workspace.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "src" / "leanalign_workspace.c"
  let weakArgs := #[
    "-I", (pkg.dir / "c" / "include").toString,
    "-I", (pkg.dir / "c" / "src").toString,
    "-I", (← getLeanIncludeDir).toString
  ]
  buildO oFile srcJob weakArgs #["-O3", "-fPIC"] "cc" getLeanTrace

target cprim_simd.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "leanalign_simd.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "src" / "leanalign_simd.c"
  let weakArgs := #[
    "-I", (pkg.dir / "c" / "include").toString,
    "-I", (pkg.dir / "c" / "src").toString,
    "-I", (← getLeanIncludeDir).toString
  ]
  buildO oFile srcJob weakArgs #["-O3", "-fPIC"] "cc" getLeanTrace

extern_lib libleanalign_cprim pkg := do
  let name := nameToStaticLib "leanalign_cprim"
  let wsO ← cprim_ws.o.fetch
  let simdO ← cprim_simd.o.fetch
  buildStaticLib (pkg.staticLibDir / name) #[wsO, simdO]

@[default_target]
lean_lib LeanAlign where
  roots := #[`LeanAlign]
  defaultFacets := #[LeanLib.leanArtsFacet, LeanLib.staticFacet]

lean_exe leanalign_test where
  root := `LeanAlignTest.Main
