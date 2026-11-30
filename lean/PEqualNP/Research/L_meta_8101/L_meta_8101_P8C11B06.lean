import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Finite
namespace Cached8101.CutNine.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g288 : G := {(0,8),(1,7),(2,5),(3,4),(4,3),(5,2),(6,0),(6,5),(7,1),(7,6),(8,8)}
theorem n288 {P : G→Prop} (D : Theory P) : ¬P g288 :=
  lastNode D _ [0,1,2,3,6,8] [1,2] (by decide) (by decide) (by decide)
def g289 : G := {(0,7),(1,8),(2,3),(3,2),(4,5),(5,4),(6,1),(6,7),(7,0),(7,6),(8,8)}
theorem n289 {P : G→Prop} (D : Theory P) : ¬P g289 :=
  lastNode D _ [0,1,2,4,6,8] [0,2] (by decide) (by decide) (by decide)
def g290 : G := {(0,7),(1,6),(2,5),(3,8),(4,3),(5,2),(6,1),(6,5),(7,0),(7,4),(8,8)}
theorem n290 {P : G→Prop} (D : Theory P) : ¬P g290 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g291 : G := {(0,8),(1,6),(2,7),(3,2),(4,5),(5,4),(6,1),(6,3),(7,7),(8,0),(8,8)}
theorem n291 {P : G→Prop} (D : Theory P) : ¬P g291 :=
  lastNode D _ [0,1,2,3,4,7] [0,1] (by decide) (by decide) (by decide)
def g292 : G := {(1,7),(2,6),(3,0),(4,5),(5,4),(5,7),(6,2),(6,4),(7,1),(7,3),(8,8)}
theorem n292 {P : G→Prop} (D : Theory P) : ¬P g292 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g293 : G := {(1,6),(2,3),(3,2),(4,0),(5,6),(5,8),(6,1),(6,4),(7,7),(8,5),(8,8)}
theorem n293 {P : G→Prop} (D : Theory P) : ¬P g293 :=
  lastNode D _ [0,1,2,4,5,7] [1,2] (by decide) (by decide) (by decide)
def g294 : G := {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(6,7),(7,0),(7,5),(8,8)}
theorem n294 {P : G→Prop} (D : Theory P) : ¬P g294 :=
  lastNode D _ [0,1,2,3,8] [0,1,2] (by decide) (by decide) (by decide)
def g295 : G := {(1,7),(2,3),(3,2),(4,0),(5,6),(6,5),(6,7),(7,1),(7,4),(8,5),(8,8)}
theorem n295 {P : G→Prop} (D : Theory P) : ¬P g295 :=
  lastNode D _ [0,1,2,4,5,8] [1,2] (by decide) (by decide) (by decide)
def g296 : G := {(1,7),(2,3),(3,2),(4,5),(5,4),(5,7),(6,0),(6,4),(7,1),(7,6),(8,8)}
theorem n296 {P : G→Prop} (D : Theory P) : ¬P g296 :=
  lastNode D _ [0,1,2,4,6,8] [1,2] (by decide) (by decide) (by decide)
def g297 : G := {(0,7),(1,5),(2,1),(3,4),(4,3),(5,6),(6,5),(6,7),(7,0),(7,2),(8,8)}
theorem n297 {P : G→Prop} (D : Theory P) : ¬P g297 :=
  lastNode D _ [0,1,2,3,5,8] [0,2] (by decide) (by decide) (by decide)
def g298 : G := {(0,7),(1,6),(2,5),(3,2),(4,5),(5,4),(6,1),(6,4),(7,0),(7,3),(8,8)}
theorem n298 {P : G→Prop} (D : Theory P) : ¬P g298 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g299 : G := {(1,8),(2,6),(3,5),(4,0),(5,3),(5,7),(6,2),(6,4),(7,7),(8,1),(8,8)}
theorem n299 {P : G→Prop} (D : Theory P) : ¬P g299 :=
  lastNode D _ [0,1,2,3,4,7] [1,2] (by decide) (by decide) (by decide)
def g300 : G := {(1,8),(2,6),(3,5),(4,0),(5,3),(5,6),(6,2),(6,4),(7,7),(8,1),(8,8)}
theorem n300 {P : G→Prop} (D : Theory P) : ¬P g300 :=
  lastNode D _ [0,1,2,3,4,7] [1,2] (by decide) (by decide) (by decide)
def g301 : G := {(1,7),(2,8),(3,5),(4,0),(5,3),(5,4),(6,6),(7,1),(7,7),(8,2),(8,8)}
theorem n301 {P : G→Prop} (D : Theory P) : ¬P g301 :=
  lastNode D _ [0,1,2,3,4,6] [1,2] (by decide) (by decide) (by decide)
def g302 : G := {(1,7),(2,6),(3,5),(4,0),(5,3),(5,8),(6,2),(6,7),(7,1),(7,4),(8,8)}
theorem n302 {P : G→Prop} (D : Theory P) : ¬P g302 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g303 : G := {(0,7),(1,6),(2,7),(3,2),(4,5),(5,4),(6,1),(6,3),(7,0),(7,8),(8,8)}
theorem n303 {P : G→Prop} (D : Theory P) : ¬P g303 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g304 : G := {(1,7),(2,6),(3,5),(4,0),(5,3),(5,8),(6,2),(6,4),(7,0),(7,1),(8,8)}
theorem n304 {P : G→Prop} (D : Theory P) : ¬P g304 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g305 : G := {(0,7),(1,6),(2,5),(3,5),(4,3),(5,2),(6,1),(6,8),(7,0),(7,4),(8,8)}
theorem n305 {P : G→Prop} (D : Theory P) : ¬P g305 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g306 : G := {(1,7),(2,6),(3,5),(4,0),(5,3),(5,7),(6,2),(6,4),(7,1),(7,8),(8,8)}
theorem n306 {P : G→Prop} (D : Theory P) : ¬P g306 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g307 : G := {(0,7),(1,6),(2,7),(3,2),(4,5),(5,4),(6,1),(6,8),(7,0),(7,3),(8,8)}
theorem n307 {P : G→Prop} (D : Theory P) : ¬P g307 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g308 : G := {(1,7),(2,6),(3,4),(4,3),(5,0),(6,2),(6,5),(7,1),(7,8),(8,7),(8,8)}
theorem n308 {P : G→Prop} (D : Theory P) : ¬P g308 :=
  lastNode D _ [0,1,2,3,5,8] [1,2] (by decide) (by decide) (by decide)
def g309 : G := {(0,8),(1,7),(2,5),(3,6),(4,6),(5,4),(6,3),(7,1),(7,5),(8,0),(8,2)}
theorem n309 {P : G→Prop} (D : Theory P) : ¬P g309 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g310 : G := {(1,8),(2,5),(3,4),(4,3),(5,0),(6,5),(6,7),(7,4),(7,6),(8,1),(8,2)}
theorem n310 {P : G→Prop} (D : Theory P) : ¬P g310 :=
  lastNode D _ [0,1,2,3,5,6] [1,2] (by decide) (by decide) (by decide)
def g311 : G := {(1,7),(2,5),(3,4),(4,3),(5,0),(6,5),(6,8),(7,1),(7,2),(8,6),(8,8)}
theorem n311 {P : G→Prop} (D : Theory P) : ¬P g311 :=
  lastNode D _ [0,1,2,3,5,6] [1,2] (by decide) (by decide) (by decide)
def g312 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,8),(7,1),(7,2),(8,0),(8,5)}
theorem n312 {P : G→Prop} (D : Theory P) : ¬P g312 :=
  lastNode D _ [0,1,2,3,5,8] [1,2] (by decide) (by decide) (by decide)
def g313 : G := {(1,8),(2,7),(3,5),(4,6),(5,0),(6,4),(6,5),(7,2),(7,4),(8,1),(8,3)}
theorem n313 {P : G→Prop} (D : Theory P) : ¬P g313 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g314 : G := {(1,8),(2,7),(3,6),(4,5),(5,0),(6,3),(6,5),(7,2),(7,4),(8,1),(8,8)}
theorem n314 {P : G→Prop} (D : Theory P) : ¬P g314 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g315 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(6,8),(7,1),(7,2),(8,0),(8,5)}
theorem n315 {P : G→Prop} (D : Theory P) : ¬P g315 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g316 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,7),(6,2),(7,5),(7,6),(8,0),(8,1)}
theorem n316 {P : G→Prop} (D : Theory P) : ¬P g316 :=
  lastNode D _ [0,1,2,3,5,6] [0,1] (by decide) (by decide) (by decide)
def g317 : G := {(1,8),(2,7),(3,4),(4,3),(5,0),(6,5),(6,8),(7,0),(7,2),(8,1),(8,6)}
theorem n317 {P : G→Prop} (D : Theory P) : ¬P g317 :=
  lastNode D _ [0,1,2,3,5,6] [1,2] (by decide) (by decide) (by decide)
def g318 : G := {(1,7),(2,6),(3,4),(4,0),(5,8),(6,2),(6,5),(7,1),(7,3),(8,0),(8,5)}
theorem n318 {P : G→Prop} (D : Theory P) : ¬P g318 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g319 : G := {(0,8),(1,6),(2,1),(3,4),(4,3),(5,7),(6,5),(7,5),(7,6),(8,0),(8,2)}
theorem n319 {P : G→Prop} (D : Theory P) : ¬P g319 :=
  lastNode D _ [0,1,2,3,5,6] [0,2] (by decide) (by decide) (by decide)
def g320 : G := {(1,6),(2,5),(3,4),(4,3),(5,0),(6,1),(6,2),(7,0),(7,8),(8,7),(8,8)}
theorem n320 {P : G→Prop} (D : Theory P) : ¬P g320 :=
  lastNode D _ [0,1,2,3,5,7] [1,2] (by decide) (by decide) (by decide)
def g321 : G := {(1,8),(2,7),(3,6),(4,5),(5,0),(6,3),(6,8),(7,0),(7,2),(8,1),(8,4)}
theorem n321 {P : G→Prop} (D : Theory P) : ¬P g321 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g322 : G := {(0,8),(1,7),(2,6),(3,2),(4,5),(5,4),(6,8),(7,1),(7,6),(8,0),(8,3)}
theorem n322 {P : G→Prop} (D : Theory P) : ¬P g322 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g323 : G := {(1,7),(2,3),(3,2),(4,0),(5,8),(6,4),(6,5),(7,1),(7,6),(8,0),(8,5)}
theorem n323 {P : G→Prop} (D : Theory P) : ¬P g323 :=
  lastNode D _ [0,1,2,4,5,6] [1,2] (by decide) (by decide) (by decide)
def g324 : G := {(1,8),(2,5),(3,4),(4,3),(5,0),(6,7),(6,8),(7,0),(7,6),(8,1),(8,2)}
theorem n324 {P : G→Prop} (D : Theory P) : ¬P g324 :=
  lastNode D _ [0,1,2,3,5,6] [1,2] (by decide) (by decide) (by decide)
def g325 : G := {(1,7),(2,8),(3,6),(4,5),(5,4),(6,2),(6,3),(7,1),(7,8),(8,0),(8,7)}
theorem n325 {P : G→Prop} (D : Theory P) : ¬P g325 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g326 : G := {(1,8),(2,3),(3,2),(4,0),(5,6),(6,5),(6,8),(7,4),(7,5),(8,1),(8,7)}
theorem n326 {P : G→Prop} (D : Theory P) : ¬P g326 :=
  lastNode D _ [0,1,2,4,5,7] [1,2] (by decide) (by decide) (by decide)
def g327 : G := {(1,8),(2,6),(3,4),(4,3),(5,7),(6,2),(6,8),(7,0),(7,5),(8,1),(8,5)}
theorem n327 {P : G→Prop} (D : Theory P) : ¬P g327 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] (by decide) (by decide) (by decide)
def g328 : G := {(1,7),(2,5),(3,4),(4,3),(5,0),(6,7),(6,8),(7,1),(7,2),(8,6),(8,8)}
theorem n328 {P : G→Prop} (D : Theory P) : ¬P g328 :=
  lastNode D _ [0,1,2,3,5,6] [1,2] (by decide) (by decide) (by decide)
def g329 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,8),(7,0),(7,5),(8,1),(8,2)}
theorem n329 {P : G→Prop} (D : Theory P) : ¬P g329 :=
  lastNode D _ [0,1,2,3,5,7] [1,2] (by decide) (by decide) (by decide)
def g330 : G := {(1,8),(2,7),(3,4),(4,0),(5,6),(6,5),(6,8),(7,2),(7,5),(8,1),(8,3)}
theorem n330 {P : G→Prop} (D : Theory P) : ¬P g330 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g331 : G := {(0,8),(1,6),(2,5),(3,4),(4,3),(5,1),(6,7),(7,6),(7,8),(8,0),(8,2)}
theorem n331 {P : G→Prop} (D : Theory P) : ¬P g331 :=
  lastNode D _ [0,1,2,3,5,6] [0,2] (by decide) (by decide) (by decide)
def g332 : G := {(0,8),(1,7),(2,6),(3,4),(4,2),(5,6),(6,5),(7,1),(7,5),(8,0),(8,3)}
theorem n332 {P : G→Prop} (D : Theory P) : ¬P g332 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g333 : G := {(1,8),(2,7),(3,6),(4,5),(5,0),(6,3),(6,7),(7,2),(7,4),(8,1),(8,8)}
theorem n333 {P : G→Prop} (D : Theory P) : ¬P g333 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g334 : G := {(1,8),(2,7),(3,6),(4,5),(5,0),(6,3),(6,4),(7,0),(7,2),(8,1),(8,8)}
theorem n334 {P : G→Prop} (D : Theory P) : ¬P g334 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g335 : G := {(1,7),(2,8),(3,6),(4,5),(5,0),(6,3),(6,4),(7,1),(7,7),(8,2),(8,8)}
theorem n335 {P : G→Prop} (D : Theory P) : ¬P g335 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
end Cached8101.CutNine.Certificate
