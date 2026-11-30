import PEqualNP.Research.L_meta_8101.L_meta_8101_P11PlaneCell
namespace Cached8101.Cross.Density
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def row9 (b : Nat) : Cell := [⟨9,false,0,2⟩,⟨12,false,1,3⟩,⟨15,true,1,3⟩,⟨17,false,1,3⟩,⟨19,false,1,3⟩,⟨22,false,1,3⟩,⟨24,false,1,3⟩,⟨27,false,1,3⟩,⟨30,true,3,4⟩,⟨33,true,3,4⟩,⟨35,false,0,0⟩,⟨40,false,0,0⟩,⟨45,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid9 : ∀b : Fin 13,Valid (row9 (9+b.val)) 9 (9+b.val) := by decide +kernel
def row10 (b : Nat) : Cell := [⟨12,false,1,3⟩,⟨15,false,1,3⟩,⟨17,false,1,3⟩,⟨20,false,1,3⟩,⟨22,false,1,3⟩,⟨25,false,1,3⟩,⟨28,true,2,4⟩,⟨30,false,1,3⟩,⟨34,true,3,4⟩,⟨37,true,3,4⟩,⟨40,false,0,0⟩,⟨45,false,0,0⟩,⟨50,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid10 : ∀b : Fin 13,Valid (row10 (9+b.val)) 10 (9+b.val) := by decide +kernel
def row11 (b : Nat) : Cell := [⟨15,false,1,3⟩,⟨17,false,1,3⟩,⟨20,false,1,3⟩,⟨22,false,1,3⟩,⟨25,false,1,3⟩,⟨28,true,2,4⟩,⟨31,true,2,4⟩,⟨34,false,2,4⟩,⟨38,true,3,4⟩,⟨41,false,2,4⟩,⟨45,false,0,0⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid11 : ∀b : Fin 13,Valid (row11 (9+b.val)) 11 (9+b.val) := by decide +kernel
def row12 (b : Nat) : Cell := [⟨17,false,1,3⟩,⟨20,true,1,3⟩,⟨22,false,1,3⟩,⟨24,false,1,3⟩,⟨28,false,2,4⟩,⟨32,true,2,4⟩,⟨35,false,2,4⟩,⟨38,false,2,4⟩,⟨42,false,2,4⟩,⟨45,false,0,0⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩,⟨60,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid12 : ∀b : Fin 13,Valid (row12 (9+b.val)) 12 (9+b.val) := by decide +kernel
def row13 (b : Nat) : Cell := [⟨19,true,1,3⟩,⟨22,true,1,3⟩,⟨25,false,2,4⟩,⟨28,false,2,4⟩,⟨32,false,2,4⟩,⟨35,false,2,4⟩,⟨39,false,2,4⟩,⟨42,false,2,4⟩,⟨46,false,2,4⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩,⟨60,false,0,0⟩,⟨65,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid13 : ∀b : Fin 13,Valid (row13 (9+b.val)) 13 (9+b.val) := by decide +kernel
def row14 (b : Nat) : Cell := [⟨22,true,1,3⟩,⟨25,false,2,4⟩,⟨28,false,2,4⟩,⟨32,false,2,4⟩,⟨35,false,2,4⟩,⟨39,false,2,4⟩,⟨42,false,2,4⟩,⟨46,false,2,4⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩,⟨60,false,0,0⟩,⟨65,false,0,0⟩,⟨70,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid14 : ∀b : Fin 13,Valid (row14 (9+b.val)) 14 (9+b.val) := by decide +kernel
def row15 (b : Nat) : Cell := [⟨24,false,2,4⟩,⟨28,false,2,4⟩,⟨31,false,2,4⟩,⟨35,false,2,4⟩,⟨39,true,2,4⟩,⟨42,false,2,4⟩,⟨45,false,0,0⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩,⟨60,false,0,0⟩,⟨65,false,0,0⟩,⟨70,false,0,0⟩,⟨75,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid15 : ∀b : Fin 13,Valid (row15 (9+b.val)) 15 (9+b.val) := by decide +kernel
def row16 (b : Nat) : Cell := [⟨27,false,2,4⟩,⟨30,false,2,4⟩,⟨34,false,2,4⟩,⟨38,false,3,4⟩,⟨42,false,3,4⟩,⟨46,false,3,4⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩,⟨60,false,0,0⟩,⟨65,false,0,0⟩,⟨70,false,0,0⟩,⟨75,false,0,0⟩,⟨80,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid16 : ∀b : Fin 13,Valid (row16 (9+b.val)) 16 (9+b.val) := by decide +kernel
def row17 (b : Nat) : Cell := [⟨30,false,3,4⟩,⟨34,false,3,4⟩,⟨38,false,3,4⟩,⟨42,false,3,4⟩,⟨46,false,3,4⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩,⟨60,false,0,0⟩,⟨65,false,0,0⟩,⟨70,false,0,0⟩,⟨75,false,0,0⟩,⟨80,false,0,0⟩,⟨85,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid17 : ∀b : Fin 13,Valid (row17 (9+b.val)) 17 (9+b.val) := by decide +kernel
def row18 (b : Nat) : Cell := [⟨33,false,3,4⟩,⟨37,false,3,4⟩,⟨41,false,3,4⟩,⟨45,false,0,0⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩,⟨60,false,0,0⟩,⟨65,false,0,0⟩,⟨70,false,0,0⟩,⟨75,false,0,0⟩,⟨80,false,0,0⟩,⟨85,false,0,0⟩,⟨90,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid18 : ∀b : Fin 13,Valid (row18 (9+b.val)) 18 (9+b.val) := by decide +kernel
def row19 (b : Nat) : Cell := [⟨35,false,0,0⟩,⟨40,false,0,0⟩,⟨45,false,0,0⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩,⟨60,false,0,0⟩,⟨65,false,0,0⟩,⟨70,false,0,0⟩,⟨75,false,0,0⟩,⟨80,false,0,0⟩,⟨85,false,0,0⟩,⟨90,false,0,0⟩,⟨95,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid19 : ∀b : Fin 13,Valid (row19 (9+b.val)) 19 (9+b.val) := by decide +kernel
def row20 (b : Nat) : Cell := [⟨40,false,0,0⟩,⟨45,false,0,0⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩,⟨60,false,0,0⟩,⟨65,false,0,0⟩,⟨70,false,0,0⟩,⟨75,false,0,0⟩,⟨80,false,0,0⟩,⟨85,false,0,0⟩,⟨90,false,0,0⟩,⟨95,false,0,0⟩,⟨100,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid20 : ∀b : Fin 13,Valid (row20 (9+b.val)) 20 (9+b.val) := by decide +kernel
def row21 (b : Nat) : Cell := [⟨45,false,0,0⟩,⟨50,false,0,0⟩,⟨55,false,0,0⟩,⟨60,false,0,0⟩,⟨65,false,0,0⟩,⟨70,false,0,0⟩,⟨75,false,0,0⟩,⟨80,false,0,0⟩,⟨85,false,0,0⟩,⟨90,false,0,0⟩,⟨95,false,0,0⟩,⟨100,false,0,0⟩,⟨105,false,0,0⟩].getD (b-9) ⟨0,false,0,0⟩
theorem valid21 : ∀b : Fin 13,Valid (row21 (9+b.val)) 21 (9+b.val) := by decide +kernel
def atSize (a b : Nat) : Cell := match a with
  | 9 => row9 b
  | 10 => row10 b
  | 11 => row11 b
  | 12 => row12 b
  | 13 => row13 b
  | 14 => row14 b
  | 15 => row15 b
  | 16 => row16 b
  | 17 => row17 b
  | 18 => row18 b
  | 19 => row19 b
  | 20 => row20 b
  | 21 => row21 b
  | _ => ⟨0,false,0,0⟩
theorem table : ∀a b : Fin 13,Valid (atSize (9+a.val) (9+b.val)) (9+a.val) (9+b.val) := by
  intro a; fin_cases a
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13
  · exact valid14
  · exact valid15
  · exact valid16
  · exact valid17
  · exact valid18
  · exact valid19
  · exact valid20
  · exact valid21
theorem lower {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (aa : 9≤A.card) (bb : 9≤B.card) : (atSize A.card B.card).floor≤edges A B:=by
  have la:=Finset.card_le_card ap; have lb:=Finset.card_le_card bp
  rw [show (sameColor c).card=21 from (by decide : ∀x,(sameColor x).card=21) c] at la
  rw [show (sameColor (!c)).card=21 from (by decide : ∀x,(sameColor x).card=21) (!c)] at lb
  have ok:=table ⟨A.card-9,by omega⟩ ⟨B.card-9,by omega⟩
  change Valid (atSize (9+(A.card-9)) (9+(B.card-9))) (9+(A.card-9)) (9+(B.card-9)) at ok
  rw [show 9+(A.card-9)=A.card by omega,show 9+(B.card-9)=B.card by omega] at ok
  exact sound ap bp _ ok
end Cached8101.Cross.Density
#print axioms Cached8101.Cross.Density.lower
