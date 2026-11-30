import PEqualNP.Research.L_meta_8101.L_meta_8101_P6LowSigns
namespace Cached8101.NineLow
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices
variable {K : Candidate} {f : V→OperandId 20} {c} {k : Nat}
def bit (C : Codes K f c k) (p : V) (i : Fin 5) := decide (p∈vertices K.A K.B (label C (first i)))
structure Rows (C : Codes K f c k) where
  p : P→V
  m : Fin k→V
  point : ∀i,p i∈core K.A K.B (!c)
  tag : ∀i : P,i.val<k → p i∈tagged f (!c)
  extra : ∀i : P,k ≤ i.val → p i∉tagged f (!c)
  injP : Function.Injective p
  mt : ∀i,m i∈tagged f c
  partner : ∀i : Fin k,f (m i)=f (p ⟨i.val,by have := C.hi; omega⟩)
  order : Monotone (fun i : Fin k => PeerSix.score (bit C (p ⟨i.val,by have := C.hi; omega⟩)))
private theorem sortedSubset {k : Nat} (S : Finset V) (count : S.card = k) (key : V → Nat) :
    ∃ e : Fin k ≃ ↥S, Monotone (fun i => key (e i)) := by
  classical
  let n (p : V) := 42 * key p + p.val
  have inj : Function.Injective n := by
    intro p q eq
    change 42 * key p + p.val = 42 * key q + q.val at eq
    exact Fin.ext (by omega)
  let I := S.image n
  have sz : I.card = k := (Finset.card_image_of_injective S inj).trans count
  let pick : ↥S → ↥I := fun p => ⟨n p,Finset.mem_image_of_mem _ p.property⟩
  have bij : Function.Bijective pick := by
    refine ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)),?_⟩
    intro z
    obtain ⟨p,ps,np⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨p,ps⟩,Subtype.ext np⟩
  let f := Equiv.ofBijective pick bij
  let e := (I.orderIsoOfFin sz).toEquiv.trans f.symm
  have val (i) : n (e i) = ((I.orderIsoOfFin sz i).val) := congrArg Subtype.val (f.apply_symm_apply _)
  refine ⟨e,fun i j ij => ?_⟩
  have le := (I.orderIsoOfFin sz).monotone ij
  change ((I.orderIsoOfFin sz i).val) ≤ ((I.orderIsoOfFin sz j).val) at le
  rw [← val,← val] at le
  change 42 * key (e i) + (e i).val.val ≤ 42 * key (e j) + (e j).val.val at le
  change key (e i) ≤ key (e j)
  omega

theorem rows (C : Codes K f c k) (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (sk : (paired f).card=k) (b : (core K.A K.B (!c)).card=8) : Nonempty (Rows C) := by
  classical
  let D := core K.A K.B (!c)
  let T := tagged f (!c)
  let X := D\T
  have tags : T.card=k := (taggedCount ho _).trans sk
  obtain ⟨E,ordered⟩ := sortedSubset T tags (fun v => PeerSix.score (bit C v))
  have size : X.card=8-k := by rw [show X=D\T from rfl,Finset.card_sdiff_of_subset (taggedInCore ho pref (!c)),show D.card=8 from b,tags]
  let U := X.orderIsoOfFin size
  let p (i : P) := if h : i.val<k then (E ⟨i.val,h⟩).val else (U ⟨i.val-k,by have := i.isLt; omega⟩).val
  let m (i : Fin k) := (tagPartner ho (E i).property).choose
  have ms (i : Fin k) := (tagPartner ho (E i).property).choose_spec
  refine ⟨⟨p,m,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i; dsimp only [p]; split
    · exact taggedInCore ho pref (!c) (E _).property
    · exact (Finset.mem_sdiff.mp (U _).property).1
  · intro i hi; simpa only [p,dif_pos hi] using (E ⟨i.val,hi⟩).property
  · intro i hi
    have no : ¬i.val<k := by omega
    simpa only [p,dif_neg no] using (Finset.mem_sdiff.mp (U ⟨i.val-k,by have := i.isLt; omega⟩).property).2
  · intro i j eq
    dsimp only [p] at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (fun x : Fin k => x.val) (E.injective (Subtype.ext eq)))
    · exact ((Finset.mem_sdiff.mp (U _).property).2 (eq ▸ (E _).property)).elim
    · exact ((Finset.mem_sdiff.mp (U _).property).2 (eq.symm ▸ (E _).property)).elim
    · have same := congrArg (fun x : Fin (8-k) => x.val) (U.injective (Subtype.ext eq))
      exact Fin.ext (by simp only at same; omega)
  · intro i
    have tg : (E i).val∈tagged f (!c) := (E i).property
    have mc : color (m i)=(!(!c)) := (ms i).1
    have col : color (m i)=c := by simpa only [Bool.not_not] using mc
    exact Finset.mem_filter.mpr ⟨mem_sameColor.mpr col,(ms i).2.1 ▸ (Finset.mem_filter.mp tg).2⟩
  · intro i; simpa only [p,dif_pos i.isLt] using (ms i).2.1
  · intro i j ij; simpa only [p,dif_pos i.isLt,dif_pos j.isLt] using ordered ij

variable {C : Codes K f c k} (I : Rows C)
def vertex (m : M) := if h : m.val<k then I.m ⟨m.val,h⟩ else (C.w ⟨m.val-k,by have := m.isLt; omega⟩).val
theorem lm (p : P) (h : p.val<k) : vertex I (mate p)=I.m ⟨p.val,h⟩ := by
  change (if h : p.val<k then _ else _) = _
  rw [dif_pos h]
  rfl
theorem lw (i : Fin (9-k)) : vertex I (line k (ownIx C i))=(C.w i).val := by
  have lo := C.lo
  have hi := C.hi
  have eq : (line k (ownIx C i)).val=k+i.val := by change (k+(i.val+2-2))%9=_; rw [Nat.add_sub_cancel,Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have late : ¬(line k (ownIx C i)).val<k := by omega
  simp only [vertex,dif_neg late]
  have e : (⟨(line k (ownIx C i)).val-k,by have := i.isLt; omega⟩ : Fin (9-k))=i := Fin.ext (by change (line k (ownIx C i)).val-k=i.val; omega)
  exact congrArg Subtype.val (congrArg C.w e)
theorem vinj (ho : ∀v,Owns K.A K.B v (f v)) : Function.Injective (vertex I) := by
  intro i j e
  dsimp only [vertex] at e
  split at e <;> split at e
  · rename_i hi hj
    have fe := (I.partner ⟨i.val,hi⟩).symm.trans ((congrArg f e).trans (I.partner ⟨j.val,hj⟩))
    have pc (s) := (coreMem.mp (I.point s)).1
    have pe := sameOwnerInjective ho ((pc _).trans (pc _).symm) fe
    exact Fin.ext (congrArg (fun x : P => x.val) (I.injP pe))
  · exact ((Finset.mem_sdiff.mp (C.w _).property).2 (e ▸ I.mt _)).elim
  · exact ((Finset.mem_sdiff.mp (C.w _).property).2 (e.symm ▸ I.mt _)).elim
  · have same := congrArg (fun x : Fin (9-k) => x.val) (C.w.injective (Subtype.ext e))
    exact Fin.ext (by simp only at same; omega)
end Cached8101.NineLow
#print axioms Cached8101.NineLow.rows

