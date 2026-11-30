import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Finite
namespace Cached8101.CutNine.Certificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def g240 : G := {(0,8),(1,7),(2,6),(3,6),(4,5),(5,4),(6,3),(7,2),(7,5),(8,0),(8,1)}
theorem n240 {P : G→Prop} (D : Theory P) : ¬P g240 :=
  lastNode D _ [0,1,2,3,4,7] [0,1] (by decide) (by decide) (by decide)
def g241 : G := {(0,8),(1,7),(2,6),(3,6),(4,5),(5,3),(6,2),(7,1),(7,8),(8,0),(8,4)}
theorem n241 {P : G→Prop} (D : Theory P) : ¬P g241 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g242 : G := {(0,8),(1,7),(2,6),(3,6),(4,5),(5,4),(6,3),(7,2),(7,8),(8,0),(8,1)}
theorem n242 {P : G→Prop} (D : Theory P) : ¬P g242 :=
  lastNode D _ [0,1,2,3,4,7] [0,1] (by decide) (by decide) (by decide)
def g243 : G := {(0,8),(1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(7,6),(8,1),(8,7)}
theorem n243 {P : G→Prop} (D : Theory P) : ¬P g243 :=
  lastNode D _ [0,1,2,3,4] [0,1,2] (by decide) (by decide) (by decide)
def g244 : G := {(0,8),(1,8),(2,6),(3,2),(4,5),(5,4),(6,7),(7,3),(7,6),(8,1),(8,7)}
theorem n244 {P : G→Prop} (D : Theory P) : ¬P g244 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g245 : G := {(0,8),(1,8),(2,7),(3,5),(4,6),(5,6),(6,4),(7,2),(7,3),(8,1),(8,5)}
theorem n245 {P : G→Prop} (D : Theory P) : ¬P g245 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g246 : G := {(1,8),(2,8),(3,7),(4,6),(5,0),(6,4),(6,5),(7,2),(7,3),(8,0),(8,1)}
theorem n246 {P : G→Prop} (D : Theory P) : ¬P g246 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g247 : G := {(0,8),(1,7),(2,8),(3,6),(4,5),(5,4),(6,2),(7,1),(7,3),(8,0),(8,6)}
theorem n247 {P : G→Prop} (D : Theory P) : ¬P g247 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g248 : G := {(1,8),(2,8),(3,7),(4,6),(5,0),(6,4),(6,7),(7,3),(7,5),(8,0),(8,2)}
theorem n248 {P : G→Prop} (D : Theory P) : ¬P g248 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g249 : G := {(0,8),(1,8),(2,7),(3,6),(4,5),(5,4),(6,7),(7,2),(7,3),(8,1),(8,6)}
theorem n249 {P : G→Prop} (D : Theory P) : ¬P g249 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g250 : G := {(1,7),(2,8),(3,7),(4,6),(5,0),(6,4),(6,5),(7,0),(7,3),(8,2),(8,8)}
theorem n250 {P : G→Prop} (D : Theory P) : ¬P g250 :=
  lastNode D _ [0,1,2,3,4,5] [1,2] (by decide) (by decide) (by decide)
def g251 : G := {(1,8),(2,7),(3,6),(4,8),(5,4),(6,3),(6,7),(7,2),(7,5),(8,0),(8,1)}
theorem n251 {P : G→Prop} (D : Theory P) : ¬P g251 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g252 : G := {(1,8),(2,5),(3,5),(4,3),(5,2),(6,7),(6,8),(7,0),(7,6),(8,1),(8,4)}
theorem n252 {P : G→Prop} (D : Theory P) : ¬P g252 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g253 : G := {(0,7),(1,6),(2,5),(3,5),(4,3),(5,2),(6,1),(6,7),(7,0),(7,4),(8,8)}
theorem n253 {P : G→Prop} (D : Theory P) : ¬P g253 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g254 : G := {(1,8),(2,6),(3,5),(4,5),(5,4),(6,2),(6,8),(7,0),(7,3),(8,1),(8,7)}
theorem n254 {P : G→Prop} (D : Theory P) : ¬P g254 :=
  lastNode D _ [0,1,2,3,4,7] [1,2] (by decide) (by decide) (by decide)
def g255 : G := {(1,8),(2,6),(3,5),(4,5),(5,4),(6,2),(6,7),(7,3),(7,8),(8,1),(8,7)}
theorem n255 {P : G→Prop} (D : Theory P) : ¬P g255 :=
  lastNode D _ [0,1,2,3,4,7] [0,1] (by decide) (by decide) (by decide)
def g256 : G := {(1,8),(2,7),(3,2),(4,5),(5,4),(6,0),(6,7),(7,6),(7,8),(8,1),(8,3)}
theorem n256 {P : G→Prop} (D : Theory P) : ¬P g256 :=
  lastNode D _ [0,1,2,3,4,6] [1,3] (by decide) (by decide) (by decide)
def g257 : G := {(1,8),(2,7),(3,6),(4,5),(5,4),(6,0),(6,7),(7,2),(7,8),(8,1),(8,3)}
theorem n257 {P : G→Prop} (D : Theory P) : ¬P g257 :=
  lastNode D _ [0,1,2,3,4,6] [1,2] (by decide) (by decide) (by decide)
def g258 : G := {(1,8),(2,7),(3,4),(4,3),(5,6),(6,5),(6,7),(7,2),(7,8),(8,1),(8,5)}
theorem n258 {P : G→Prop} (D : Theory P) : ¬P g258 :=
  lastNode D _ [0,1,2,3,5] [0,1,2] (by decide) (by decide) (by decide)
def g259 : G := {(1,8),(2,7),(3,8),(4,5),(5,4),(6,0),(6,3),(7,2),(7,6),(8,1),(8,7)}
theorem n259 {P : G→Prop} (D : Theory P) : ¬P g259 :=
  lastNode D _ [0,1,2,3,4,6] [1,2] (by decide) (by decide) (by decide)
def g260 : G := {(1,8),(2,7),(3,6),(4,7),(5,4),(6,0),(6,3),(7,2),(7,8),(8,1),(8,5)}
theorem n260 {P : G→Prop} (D : Theory P) : ¬P g260 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g261 : G := {(0,7),(1,6),(2,6),(3,2),(4,5),(5,4),(6,1),(6,7),(7,0),(7,3),(8,8)}
theorem n261 {P : G→Prop} (D : Theory P) : ¬P g261 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g262 : G := {(1,8),(2,6),(3,5),(4,5),(5,4),(6,2),(6,7),(7,0),(7,3),(8,1),(8,8)}
theorem n262 {P : G→Prop} (D : Theory P) : ¬P g262 :=
  lastNode D _ [0,1,2,3,4,7] [1,2] (by decide) (by decide) (by decide)
def g263 : G := {(1,8),(2,8),(3,6),(4,5),(5,4),(6,3),(6,7),(7,0),(7,2),(8,1),(8,5)}
theorem n263 {P : G→Prop} (D : Theory P) : ¬P g263 :=
  lastNode D _ [0,1,2,3,4,7] [1,3] (by decide) (by decide) (by decide)
def g264 : G := {(1,8),(2,7),(3,5),(4,5),(5,4),(6,3),(6,8),(7,2),(7,6),(8,0),(8,1)}
theorem n264 {P : G→Prop} (D : Theory P) : ¬P g264 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g265 : G := {(1,8),(2,7),(3,5),(4,5),(5,4),(6,3),(6,8),(7,0),(7,2),(8,1),(8,6)}
theorem n265 {P : G→Prop} (D : Theory P) : ¬P g265 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g266 : G := {(1,8),(2,7),(3,6),(4,7),(5,4),(6,3),(6,5),(7,2),(7,8),(8,0),(8,1)}
theorem n266 {P : G→Prop} (D : Theory P) : ¬P g266 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g267 : G := {(0,7),(1,5),(2,5),(3,4),(4,3),(5,2),(6,1),(6,7),(7,0),(7,6),(8,8)}
theorem n267 {P : G→Prop} (D : Theory P) : ¬P g267 :=
  lastNode D _ [0,1,2,3,6,8] [0,2] (by decide) (by decide) (by decide)
def g268 : G := {(0,7),(1,6),(2,5),(3,6),(4,3),(5,2),(6,1),(7,0),(7,4),(8,5),(8,8)}
theorem n268 {P : G→Prop} (D : Theory P) : ¬P g268 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g269 : G := {(0,7),(1,5),(2,5),(3,4),(4,3),(5,2),(6,1),(6,4),(7,0),(7,6),(8,8)}
theorem n269 {P : G→Prop} (D : Theory P) : ¬P g269 :=
  lastNode D _ [0,1,2,3,6,8] [0,2] (by decide) (by decide) (by decide)
def g270 : G := {(0,7),(1,6),(2,6),(3,2),(4,5),(5,4),(6,1),(7,0),(7,3),(8,7),(8,8)}
theorem n270 {P : G→Prop} (D : Theory P) : ¬P g270 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g271 : G := {(0,8),(1,6),(2,5),(3,5),(4,3),(5,2),(6,1),(6,4),(7,7),(8,0),(8,8)}
theorem n271 {P : G→Prop} (D : Theory P) : ¬P g271 :=
  lastNode D _ [0,1,2,3,4,7] [0,1] (by decide) (by decide) (by decide)
def g272 : G := {(0,7),(1,6),(2,5),(3,7),(4,3),(5,2),(6,1),(6,4),(7,0),(7,5),(8,8)}
theorem n272 {P : G→Prop} (D : Theory P) : ¬P g272 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g273 : G := {(1,8),(2,8),(3,7),(4,5),(5,4),(6,2),(6,5),(7,3),(7,6),(8,0),(8,1)}
theorem n273 {P : G→Prop} (D : Theory P) : ¬P g273 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g274 : G := {(1,8),(2,7),(3,6),(4,7),(5,4),(6,3),(6,5),(7,0),(7,2),(8,1),(8,8)}
theorem n274 {P : G→Prop} (D : Theory P) : ¬P g274 :=
  lastNode D _ [0,1,2,3,4,5] [0,1] (by decide) (by decide) (by decide)
def g275 : G := {(1,8),(2,7),(3,8),(4,5),(5,4),(6,3),(6,7),(7,2),(7,6),(8,0),(8,1)}
theorem n275 {P : G→Prop} (D : Theory P) : ¬P g275 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g276 : G := {(1,8),(2,7),(3,4),(4,3),(5,8),(6,5),(6,7),(7,2),(7,6),(8,1),(8,5)}
theorem n276 {P : G→Prop} (D : Theory P) : ¬P g276 :=
  lastNode D _ [0,1,2,3,5,6] [0,1] (by decide) (by decide) (by decide)
def g277 : G := {(1,8),(2,7),(3,5),(4,5),(5,3),(6,4),(6,8),(7,2),(7,4),(8,1),(8,6)}
theorem n277 {P : G→Prop} (D : Theory P) : ¬P g277 :=
  lastNode D _ [0,1,2,3,4,6] [0,1] (by decide) (by decide) (by decide)
def g278 : G := {(0,6),(1,8),(2,5),(3,4),(4,3),(5,2),(6,5),(7,6),(7,8),(8,1),(8,7)}
theorem n278 {P : G→Prop} (D : Theory P) : ¬P g278 :=
  lastNode D _ [0,1,2,3,6,7] [0,1] (by decide) (by decide) (by decide)
def g279 : G := {(0,7),(1,5),(2,3),(3,2),(4,6),(5,4),(6,4),(6,5),(7,0),(7,1),(8,8)}
theorem n279 {P : G→Prop} (D : Theory P) : ¬P g279 :=
  lastNode D _ [0,1,2,4,5,8] [0,1] (by decide) (by decide) (by decide)
def g280 : G := {(1,5),(2,3),(3,2),(4,0),(5,1),(5,4),(6,0),(6,8),(7,7),(8,6),(8,8)}
theorem n280 {P : G→Prop} (D : Theory P) : ¬P g280 :=
  lastNode D _ [0,1,2,4,6,7] [1,2] (by decide) (by decide) (by decide)
def g281 : G := {(0,7),(1,6),(2,4),(3,5),(4,5),(5,3),(6,1),(6,4),(7,0),(7,2),(8,8)}
theorem n281 {P : G→Prop} (D : Theory P) : ¬P g281 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
def g282 : G := {(1,6),(2,3),(3,2),(4,0),(5,7),(6,1),(6,4),(7,0),(7,5),(8,5),(8,8)}
theorem n282 {P : G→Prop} (D : Theory P) : ¬P g282 :=
  lastNode D _ [0,1,2,4,5,8] [1,2] (by decide) (by decide) (by decide)
def g283 : G := {(1,7),(2,6),(3,5),(4,0),(5,3),(6,2),(6,4),(7,0),(7,1),(8,5),(8,8)}
theorem n283 {P : G→Prop} (D : Theory P) : ¬P g283 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g284 : G := {(1,6),(2,5),(3,0),(4,7),(5,2),(5,4),(6,1),(6,3),(7,0),(7,4),(8,8)}
theorem n284 {P : G→Prop} (D : Theory P) : ¬P g284 :=
  lastNode D _ [0,1,2,3,4,8] [1,2] (by decide) (by decide) (by decide)
def g285 : G := {(1,6),(2,4),(3,0),(4,2),(5,4),(5,7),(6,1),(6,3),(7,0),(7,5),(8,8)}
theorem n285 {P : G→Prop} (D : Theory P) : ¬P g285 :=
  lastNode D _ [0,1,2,3,5,8] [1,2] (by decide) (by decide) (by decide)
def g286 : G := {(1,8),(2,6),(3,5),(4,0),(5,3),(5,4),(6,0),(6,2),(7,7),(8,1),(8,8)}
theorem n286 {P : G→Prop} (D : Theory P) : ¬P g286 :=
  lastNode D _ [0,1,2,3,4,7] [1,2] (by decide) (by decide) (by decide)
def g287 : G := {(0,7),(1,6),(2,8),(3,2),(4,5),(5,4),(6,1),(6,7),(7,0),(7,3),(8,8)}
theorem n287 {P : G→Prop} (D : Theory P) : ¬P g287 :=
  lastNode D _ [0,1,2,3,4,8] [0,1] (by decide) (by decide) (by decide)
end Cached8101.CutNine.Certificate
