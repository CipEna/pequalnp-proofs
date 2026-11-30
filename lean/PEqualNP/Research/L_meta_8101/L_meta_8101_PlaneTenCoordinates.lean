import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitGeometry
namespace Cached8101.Plane21
open SixCore (core coreMem taggedInCore)
def neg (i : F) : Nat := (21-i.val)%21
def P (c : Bool) (i : F) : V := if c then ⟨i.val,by omega⟩ else ⟨21+neg i,by have := Nat.mod_lt (21-i.val) (by decide : 0<21); dsimp [neg]; omega⟩
def L (c : Bool) (i : F) : V := if c then ⟨21+i.val,by omega⟩ else ⟨neg i,by dsimp [neg]; have := Nat.mod_lt (21-i.val) (by decide : 0<21); omega⟩
def dp (c : Bool) (v : V) : F := ⟨(if c then v.val%21 else (21-v.val%21)%21),by split <;> apply Nat.mod_lt _ (by decide)⟩
def dl (c : Bool) (v : V) : F := ⟨(if c then v.val%21 else (21-v.val%21)%21),by split <;> apply Nat.mod_lt _ (by decide)⟩
theorem Pcol : ∀ c i, color (P c i)=c := by decide
theorem Lcol : ∀ c i, color (L c i)=!c := by decide
theorem deP : ∀ c i, dp c (P c i)=i := by decide
theorem deL : ∀ c i, dl c (L c i)=i := by decide
theorem backP : ∀ c v, color v=c → P c (dp c v)=v := by decide
theorem backL : ∀ c v, color v=(!c) → L c (dl c v)=v := by decide
theorem Pinj (c) : Function.Injective (P c) := Function.LeftInverse.injective (deP c)
theorem Linj (c) : Function.Injective (L c) := Function.LeftInverse.injective (deL c)
set_option maxRecDepth 10000 in
theorem planeEncoding : ∀ c (q l : F), inc q l=true ↔ P c q ∈ near (L c l) := by decide

def shoreSet (c : Bool) (D : Finset V) := D.image (dp c)
theorem shoreCard {c D} (sd : D ⊆ sameColor c) : (shoreSet c D).card=D.card := by
  apply Finset.card_image_of_injOn
  intro v hv w hw eq
  exact (backP c v (mem_sameColor.mp (sd hv))).symm.trans ((congrArg (P c) eq).trans (backP c w (mem_sameColor.mp (sd hw))))
theorem onShore {c D q} (sd : D ⊆ sameColor c) (qm : q ∈ shoreSet c D) : P c q ∈ D := by
  obtain ⟨v,vm,rfl⟩ := Finset.mem_image.mp qm
  rwa [backP c v (mem_sameColor.mp (sd vm))]

theorem padTwo {X : Finset F} (two : X.card≤2) : ∃ a b : F, ∀ x ∈ X, x=a ∨ x=b := by
  by_cases e : X.Nonempty
  · obtain ⟨a,ax⟩ := e
    have er := Finset.card_erase_add_one ax
    by_cases o : (X.erase a).Nonempty
    · obtain ⟨b,bm⟩ := o
      exact ⟨a,b,fun x xm => or_iff_not_imp_left.mpr (fun ne => Finset.card_le_one.mp (by omega) x (Finset.mem_erase.mpr ⟨ne,xm⟩) b bm)⟩
    · exact ⟨a,a,fun x xm => .inl (by by_contra ne; exact o ⟨x,Finset.mem_erase.mpr ⟨ne,xm⟩⟩)⟩
  · exact ⟨0,0,fun x xm => (e ⟨x,xm⟩).elim⟩

theorem expandTriple {c D p l} (sd : D ⊆ sameColor c) {X : Finset V}
    (cx : X ⊆ sameColor (!c)) (w : X.card ≤ 3) (lx : l∈X) (cov : D.erase p ⊆ X.biUnion near) :
    ∃ a b, Covered (shoreSet c D) (dp c p) (dl c l) a b := by
  let Y := (X.erase l).image (dl c)
  have er := Finset.card_erase_add_one lx
  have sz : Y.card≤(X.erase l).card := Finset.card_image_le
  obtain ⟨a,b,ab⟩ := padTwo (X := Y) (by omega)
  refine ⟨a,b,fun q qm => ?_⟩
  by_cases eq : q=dp c p
  · exact .inl eq
  have ne : P c q ≠ p := fun h => eq ((deP c q).symm.trans (congrArg (dp c) h))
  obtain ⟨t,tx,qt⟩ := Finset.mem_biUnion.mp (cov (Finset.mem_erase.mpr ⟨ne,onShore sd qm⟩))
  have hit : inc q (dl c t)=true := (planeEncoding c q _).mpr ((backL c t (mem_sameColor.mp (cx tx))).symm ▸ qt)
  by_cases same : t=l
  · exact .inr (.inl (same ▸ hit))
  have ym : dl c t ∈ Y := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨same,tx⟩)
  rcases ab _ ym with h|h
  · exact .inr (.inr (.inl (h ▸ hit)))
  · exact .inr (.inr (.inr (h ▸ hit)))

theorem matchedPencilThree (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : 7 ≤ (paired f).card)
    {c j} (unique : pureSigns K f c = {j}) {l} (tag : l∈tagged f (!c)) :
    (near l ∩ core K.A K.B c).card ≤ 3 := by
  obtain ⟨a,ac,al,_⟩ := tagPartner ho tag
  simp only [Bool.not_not] at ac
  have b := Finset.card_insert_le a (near l)
  rw [nearFive] at b
  have n := taggedCount ho c
  obtain ⟨p,pt,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (insert a (near l)).card < (tagged f c).card by omega)
  have pn : p ∉ near l := fun h => miss (Finset.mem_insert_of_mem h)
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have different : f p ≠ f l := fun h => miss (Finset.mem_insert.mpr (.inl (sameOwnerInjective ho (pc.trans ac.symm) (h.trans al.symm))))
  have budget := Restricted.matchedAvoidTaggedPencil K ho pref tight (by omega) unique pt tag different
  have sub : near l ∩ core K.A K.B c ⊆ near l ∩ (core K.A K.B c).erase p := by
    intro q qm; obtain ⟨i,d⟩ := Finset.mem_inter.mp qm
    exact Finset.mem_inter.mpr ⟨i,Finset.mem_erase.mpr ⟨fun e => pn (e ▸ i),d⟩⟩
  exact (Finset.card_le_card sub).trans budget
end Cached8101.Plane21
#print axioms Cached8101.Plane21.matchedPencilThree
