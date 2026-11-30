import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Finite
namespace Cached8101.CutNine.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g384 : G := {(2,7),(3,8),(4,5),(5,4),(5,6),(6,0),(6,1),(7,2),(7,8),(8,3),(8,7)}
theorem n384 {P : G→Prop} (D : Theory P) : ¬P g384 :=
  lastNode D _ [0,1,2,3,4,6] [2,3] (by decide) (by decide) (by decide)
def g385 : G := {(2,8),(3,4),(4,3),(5,6),(5,7),(6,0),(6,1),(7,5),(7,8),(8,2),(8,7)}
theorem n385 {P : G→Prop} (D : Theory P) : ¬P g385 :=
  lastNode D _ [0,1,2,3,5,6] [2,3] (by decide) (by decide) (by decide)
def g386 : G := {(2,8),(3,4),(4,3),(5,1),(5,4),(6,7),(6,8),(7,1),(7,6),(8,0),(8,2)}
theorem n386 {P : G→Prop} (D : Theory P) : ¬P g386 :=
  lastNode D _ [0,1,2,3,5,6] [0,2] (by decide) (by decide) (by decide)
def g387 : G := {(1,8),(2,8),(3,7),(4,5),(5,4),(6,0),(6,5),(7,0),(7,3),(8,1),(8,2)}
theorem n387 {P : G→Prop} (D : Theory P) : ¬P g387 :=
  lastNode D _ [0,1,2,3,4,6] [1,2] (by decide) (by decide) (by decide)
def g388 : G := {(1,8),(2,7),(3,5),(4,8),(5,3),(6,4),(6,5),(7,2),(7,4),(8,0),(8,1)}
theorem n388 {P : G→Prop} (D : Theory P) : ¬P g388 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g389 : G := {(2,8),(3,7),(4,6),(5,1),(5,7),(6,1),(6,4),(7,3),(7,8),(8,0),(8,2)}
theorem n389 {P : G→Prop} (D : Theory P) : ¬P g389 :=
  lastNode D _ [0,1,2,3,4,5] [0,2] (by decide) (by decide) (by decide)
def g390 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,1),(7,2),(8,0),(8,8)}
theorem n390 {P : G→Prop} (D : Theory P) : ¬P g390 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g391 : G := {(1,0),(2,8),(3,7),(4,7),(5,6),(6,5),(6,8),(7,3),(7,4),(8,0),(8,2)}
theorem n391 {P : G→Prop} (D : Theory P) : ¬P g391 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g392 : G := {(1,8),(2,7),(3,7),(4,5),(5,4),(6,0),(6,8),(7,2),(7,3),(8,0),(8,1)}
theorem n392 {P : G→Prop} (D : Theory P) : ¬P g392 :=
  lastNode D _ [0,1,2,3,4,6] [1,2] (by decide) (by decide) (by decide)
def g393 : G := {(2,8),(3,7),(4,5),(5,4),(5,6),(6,1),(6,8),(7,0),(7,3),(8,1),(8,2)}
theorem n393 {P : G→Prop} (D : Theory P) : ¬P g393 :=
  lastNode D _ [0,1,2,3,4,6] [0,2] (by decide) (by decide) (by decide)
def g394 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,2),(6,3),(7,0),(7,8),(8,0),(8,1)}
theorem n394 {P : G→Prop} (D : Theory P) : ¬P g394 :=
  lastNode D _ [0,1,2,3,4,7] [1,2] (by decide) (by decide) (by decide)
def g395 : G := {(2,8),(3,7),(4,6),(5,1),(5,7),(6,4),(6,8),(7,1),(7,3),(8,0),(8,2)}
theorem n395 {P : G→Prop} (D : Theory P) : ¬P g395 :=
  lastNode D _ [0,1,2,3,4,5] [0,2] (by decide) (by decide) (by decide)
def g396 : G := {(1,8),(2,7),(3,4),(4,3),(5,8),(6,5),(6,7),(7,2),(7,5),(8,0),(8,1)}
theorem n396 {P : G→Prop} (D : Theory P) : ¬P g396 :=
  lastNode D _ [0,1,2,3,5,6] [0,1] (by decide) (by decide) (by decide)
def g397 : G := {(1,7),(2,6),(3,5),(4,5),(5,4),(6,2),(6,3),(7,0),(7,1),(8,0),(8,8)}
theorem n397 {P : G→Prop} (D : Theory P) : ¬P g397 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g398 : G := {(2,7),(3,6),(4,5),(5,4),(5,7),(6,0),(6,3),(7,1),(7,2),(8,1),(8,8)}
theorem n398 {P : G→Prop} (D : Theory P) : ¬P g398 :=
  lastNode D _ [0,1,2,3,4,8] [0,2] (by decide) (by decide) (by decide)
def g399 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(6,2),(6,3),(7,0),(7,1),(8,0),(8,8)}
theorem n399 {P : G→Prop} (D : Theory P) : ¬P g399 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g400 : G := {(2,7),(3,6),(4,5),(5,4),(5,7),(6,1),(6,3),(7,0),(7,2),(8,1),(8,8)}
theorem n400 {P : G→Prop} (D : Theory P) : ¬P g400 :=
  lastNode D _ [0,1,2,3,4,8] [0,2] (by decide) (by decide) (by decide)
def g401 : G := {(2,8),(3,6),(4,5),(5,1),(5,4),(6,0),(6,3),(7,1),(7,7),(8,2),(8,8)}
theorem n401 {P : G→Prop} (D : Theory P) : ¬P g401 :=
  lastNode D _ [0,1,2,3,4,7] [0,2] (by decide) (by decide) (by decide)
def g402 : G := {(0,6),(1,8),(2,7),(3,5),(4,5),(5,4),(6,8),(7,2),(7,3),(8,1),(8,6)}
theorem n402 {P : G→Prop} (D : Theory P) : ¬P g402 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g403 : G := {(1,8),(2,7),(3,5),(4,5),(5,4),(6,0),(6,8),(7,2),(7,3),(8,0),(8,1)}
theorem n403 {P : G→Prop} (D : Theory P) : ¬P g403 :=
  lastNode D _ [0,1,2,3,4,6] [1,2] (by decide) (by decide) (by decide)
def g404 : G := {(1,0),(2,8),(3,7),(4,7),(5,6),(6,4),(6,5),(7,3),(7,8),(8,0),(8,2)}
theorem n404 {P : G→Prop} (D : Theory P) : ¬P g404 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g405 : G := {(1,0),(2,8),(3,7),(4,7),(5,6),(6,4),(6,5),(7,0),(7,3),(8,2),(8,8)}
theorem n405 {P : G→Prop} (D : Theory P) : ¬P g405 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g406 : G := {(0,6),(1,8),(2,8),(3,7),(4,5),(5,4),(6,5),(7,2),(7,3),(8,1),(8,6)}
theorem n406 {P : G→Prop} (D : Theory P) : ¬P g406 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g407 : G := {(1,8),(2,8),(3,7),(4,5),(5,4),(6,0),(6,5),(7,2),(7,3),(8,0),(8,1)}
theorem n407 {P : G→Prop} (D : Theory P) : ¬P g407 :=
  lastNode D _ [0,1,2,3,4,6] [1,2] (by decide) (by decide) (by decide)
def g408 : G := {(2,7),(3,4),(4,3),(5,1),(5,7),(6,1),(6,8),(7,0),(7,2),(8,6),(8,8)}
theorem n408 {P : G→Prop} (D : Theory P) : ¬P g408 :=
  lastNode D _ [0,1,2,3,5,6] [0,2] (by decide) (by decide) (by decide)
def g409 : G := {(2,8),(3,6),(4,7),(5,1),(5,8),(6,3),(6,4),(7,1),(7,4),(8,0),(8,2)}
theorem n409 {P : G→Prop} (D : Theory P) : ¬P g409 :=
  lastNode D _ [0,1,2,3,4,5] [0,2] (by decide) (by decide) (by decide)
def g410 : G := {(1,8),(2,5),(3,4),(4,3),(5,7),(6,0),(6,8),(7,0),(7,5),(8,1),(8,2)}
theorem n410 {P : G→Prop} (D : Theory P) : ¬P g410 :=
  lastNode D _ [0,1,2,3,5,6] [1,2] (by decide) (by decide) (by decide)
def g411 : G := {(1,8),(2,3),(3,2),(4,7),(5,4),(6,5),(6,8),(7,4),(7,5),(8,0),(8,1)}
theorem n411 {P : G→Prop} (D : Theory P) : ¬P g411 :=
  lastNode D _ [0,1,2,4,5,6] [0,1] (by decide) (by decide) (by decide)
def g412 : G := {(0,8),(1,6),(2,5),(3,6),(4,5),(5,4),(6,3),(7,2),(7,8),(8,0),(8,1)}
theorem n412 {P : G→Prop} (D : Theory P) : ¬P g412 :=
  lastNode D _ [0,1,2,3,4,7] [0,1] (by decide) (by decide) (by decide)
def g413 : G := {(1,8),(2,7),(3,5),(4,5),(5,4),(6,3),(6,7),(7,0),(7,2),(8,1),(8,8)}
theorem n413 {P : G→Prop} (D : Theory P) : ¬P g413 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g414 : G := {(1,8),(2,7),(3,7),(4,5),(5,4),(6,3),(6,8),(7,2),(7,5),(8,0),(8,1)}
theorem n414 {P : G→Prop} (D : Theory P) : ¬P g414 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g415 : G := {(0,7),(1,6),(2,5),(3,6),(4,5),(5,4),(6,3),(7,0),(7,2),(8,1),(8,8)}
theorem n415 {P : G→Prop} (D : Theory P) : ¬P g415 :=
  lastNode D _ [0,1,2,3,4,8] [0,2] (by decide) (by decide) (by decide)
def g416 : G := {(1,6),(2,7),(3,6),(4,5),(5,4),(6,3),(6,7),(7,0),(7,2),(8,1),(8,8)}
theorem n416 {P : G→Prop} (D : Theory P) : ¬P g416 :=
  lastNode D _ [0,1,2,3,4,8] [0,2] (by decide) (by decide) (by decide)
def g417 : G := {(1,7),(2,6),(3,5),(4,5),(5,4),(6,2),(6,7),(7,0),(7,1),(8,3),(8,8)}
theorem n417 {P : G→Prop} (D : Theory P) : ¬P g417 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g418 : G := {(1,8),(2,6),(3,5),(4,5),(5,4),(6,0),(6,2),(7,3),(7,7),(8,1),(8,8)}
theorem n418 {P : G→Prop} (D : Theory P) : ¬P g418 :=
  lastNode D _ [0,1,2,3,4,7] [0,1] (by decide) (by decide) (by decide)
def g419 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(6,0),(6,3),(7,2),(7,5),(8,1),(8,8)}
theorem n419 {P : G→Prop} (D : Theory P) : ¬P g419 :=
  lastNode D _ [0,1,2,3,4,8] [0,2] (by decide) (by decide) (by decide)
def g420 : G := {(1,8),(2,7),(3,2),(4,5),(5,4),(6,3),(6,7),(7,6),(7,8),(8,0),(8,1)}
theorem n420 {P : G→Prop} (D : Theory P) : ¬P g420 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g421 : G := {(0,4),(1,8),(2,7),(3,6),(4,6),(5,8),(6,3),(7,2),(7,5),(8,1),(8,5)}
theorem n421 {P : G→Prop} (D : Theory P) : ¬P g421 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g422 : G := {(1,8),(2,5),(3,5),(4,3),(5,2),(6,7),(6,8),(7,4),(7,6),(8,0),(8,1)}
theorem n422 {P : G→Prop} (D : Theory P) : ¬P g422 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g423 : G := {(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,0),(7,2),(8,1),(8,8)}
theorem n423 {P : G→Prop} (D : Theory P) : ¬P g423 :=
  lastNode D _ [0,1,2,3,4,8] [0,2] (by decide) (by decide) (by decide)
def g424 : G := {(1,8),(2,5),(3,8),(4,3),(5,2),(6,5),(6,7),(7,4),(7,6),(8,0),(8,1)}
theorem n424 {P : G→Prop} (D : Theory P) : ¬P g424 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g425 : G := {(0,8),(1,7),(2,6),(3,5),(4,5),(5,4),(6,2),(6,4),(7,1),(7,3),(8,8)}
theorem n425 {P : G→Prop} (D : Theory P) : ¬P g425 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g426 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,2),(6,3),(7,1),(7,5),(8,8)}
theorem n426 {P : G→Prop} (D : Theory P) : ¬P g426 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g427 : G := {(0,8),(1,7),(2,7),(3,6),(4,5),(5,4),(6,3),(6,5),(7,1),(7,2),(8,8)}
theorem n427 {P : G→Prop} (D : Theory P) : ¬P g427 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g428 : G := {(1,8),(2,6),(3,7),(4,5),(5,4),(6,2),(6,4),(7,3),(7,5),(8,0),(8,1)}
theorem n428 {P : G→Prop} (D : Theory P) : ¬P g428 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] (by decide) (by decide) (by decide)
def g429 : G := {(1,7),(2,6),(3,8),(4,3),(5,8),(6,2),(6,5),(7,0),(7,1),(8,4),(8,5)}
theorem n429 {P : G→Prop} (D : Theory P) : ¬P g429 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g430 : G := {(1,4),(2,8),(3,6),(4,7),(5,7),(6,0),(6,3),(7,5),(7,8),(8,2),(8,5)}
theorem n430 {P : G→Prop} (D : Theory P) : ¬P g430 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g431 : G := {(1,5),(2,7),(3,6),(4,8),(5,8),(6,3),(6,4),(7,0),(7,2),(8,4),(8,5)}
theorem n431 {P : G→Prop} (D : Theory P) : ¬P g431 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
end Cached8101.CutNine.Certificate
