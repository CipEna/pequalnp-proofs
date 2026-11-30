import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SevenPorts
import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenSixCoordinates
namespace Cached8101.SevenTenProjection
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near
variable {K : Candidate} {f : V→OperandId 20} {c} {T : TenPool K f c} {n : Nat}
def own (i : Fin 3) : A := ⟨i.val,by omega⟩
def aux (i : Fin 2) : A := ⟨3+i.val,by omega⟩
def label (R : Ports K f c T n) (i : A) : OperandId 20 :=
  if h : i.val<3 then f (R.w ⟨i.val,h⟩).val else R.z ⟨i.val-3,by have := i.isLt; omega⟩
theorem lu (R : Ports K f c T n) (u : Fin 3) : label R (own u)=f (R.w u).val := by fin_cases u <;> rfl
theorem lz (R : Ports K f c T n) (z : Fin 2) : label R (aux z)=R.z z := by fin_cases z <;> rfl
structure Indices (R : Ports K f c T n) where
  p : P→V
  m : Fin 7→V
  point : ∀i,p i∈core K.A K.B (!c)
  taggedP : ∀(i : P),i.val<7 → p i∈tagged f (!c)
  injP : Function.Injective p
  taggedM : ∀i,m i∈tagged f c
  partner : ∀i : Fin 7,f (m i)=f (p ⟨i.val,by omega⟩)
  order : Monotone (fun i : Fin 7 => PeerSix.score (fun u : A => decide (p ⟨i.val,by omega⟩∈vertices K.A K.B (label R u))))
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

theorem coordinates (R : Ports K f c T n) (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (seven : (paired f).card=7) (small : (core K.A K.B (!c)).card=8) :
    Nonempty (Indices R) := by
  classical
  let D := core K.A K.B (!c)
  let T := tagged f (!c)
  let X := D\T
  have tags : T.card=7 := (taggedCount ho (!c)).trans seven
  let key (p : V) := PeerSix.score (fun u : A => decide (p∈vertices K.A K.B (label R u)))
  obtain ⟨E,ordered⟩ := sortedSubset T tags key
  have size : X.card=1 := by rw [show X=D\T from rfl,Finset.card_sdiff_of_subset (taggedInCore ho pref (!c)),show D.card=8 from small,tags]
  let X1 := X.orderIsoOfFin size
  let p (i : P) := if h : i.val<7 then (E ⟨i.val,h⟩).val else (X1 ⟨i.val-7,by have := i.isLt; omega⟩).val
  let m (i : Fin 7) := (tagPartner ho (E i).property).choose
  have ms (i : Fin 7) := (tagPartner ho (E i).property).choose_spec
  refine ⟨⟨p,m,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i; dsimp only [p]; split
    · exact taggedInCore ho pref (!c) (E _).property
    · exact (Finset.mem_sdiff.mp (X1 _).property).1
  · intro i hi; simpa only [p,dif_pos hi] using (E ⟨i.val,hi⟩).property
  · intro i j eq
    dsimp only [p] at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (fun x : Fin 7 => x.val) (E.injective (Subtype.ext eq)))
    · exact ((Finset.mem_sdiff.mp (X1 _).property).2 (eq ▸ (E _).property)).elim
    · exact ((Finset.mem_sdiff.mp (X1 _).property).2 (eq.symm ▸ (E _).property)).elim
    · rename_i hi hj; exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  · intro i
    have tg : (E i).val∈tagged f (!c) := (E i).property
    have mc : color (m i)=(!(!c)) := (ms i).1
    have col : color (m i)=c := by simpa only [Bool.not_not] using mc
    exact Finset.mem_filter.mpr ⟨mem_sameColor.mpr col,(ms i).2.1 ▸ (Finset.mem_filter.mp tg).2⟩
  · intro i; simpa only [p,dif_pos i.isLt] using (ms i).2.1
  · intro i j ij
    simpa only [key,p,dif_pos i.isLt,dif_pos j.isLt] using ordered ij

variable {R : Ports K f c T n} (I : Indices R)
def vertex (i : M) : V := if h : i.val<7 then I.m ⟨i.val,h⟩ else (R.w ⟨i.val-7,by have := i.isLt; omega⟩).val
theorem vm (p : P) (hp : p.val<7) : vertex I (mate p)=I.m ⟨p.val,hp⟩ := by
  change (if h : p.val<7 then I.m ⟨p.val,h⟩ else _) = _
  rw [dif_pos hp]
theorem vl (u : Fin 3) : vertex I (line (own u))=(R.w u).val := by fin_cases u <;> rfl
theorem firstLine : vertex I (line 3)=(R.w 0).val := rfl
theorem vinj (ho : ∀v,Owns K.A K.B v (f v)) : Function.Injective (vertex I) := by
  intro i j eq
  dsimp only [vertex] at eq
  split at eq <;> split at eq
  · rename_i hi hj
    have fe := (I.partner ⟨i.val,hi⟩).symm.trans ((congrArg f eq).trans (I.partner ⟨j.val,hj⟩))
    have pc (s) := (coreMem.mp (I.point s)).1
    have same := sameOwnerInjective ho ((pc _).trans (pc _).symm) fe
    exact Fin.ext (congrArg (fun x : P => x.val) (I.injP same))
  · exact ((Finset.mem_sdiff.mp (R.w _).property).2 (eq ▸ I.taggedM _)).elim
  · exact ((Finset.mem_sdiff.mp (R.w _).property).2 (eq.symm ▸ I.taggedM _)).elim
  · have e := congrArg Fin.val (R.w.injective (Subtype.ext eq))
    exact Fin.ext (by simp only at e; omega)
theorem linj (R : Ports K f c T n) (ho : ∀v,Owns K.A K.B v (f v)) : Function.Injective (label R) := by
  intro i j eq
  dsimp only [label] at eq
  split at eq <;> split at eq
  · have pc (s) := (coreMem.mp (Finset.mem_sdiff.mp (R.w s).property).1).1
    have e := sameOwnerInjective ho ((pc _).trans (pc _).symm) eq
    exact Fin.ext (congrArg (fun x : Fin 3 => x.val) (R.w.injective (Subtype.ext e)))
  · exact (memUnused.mp (R.unused _) _ eq).elim
  · exact (memUnused.mp (R.unused _) _ eq.symm).elim
  · have e := congrArg Fin.val (R.injZ eq)
    exact Fin.ext (by simp only at e; omega)
theorem labelNe (p : P) (hp : p.val<7) (i : A) : label R i≠f (I.p p) ∧ label R i≠T.frame.j := by
  dsimp only [label]
  split
  · rename_i h
    have outside := (Finset.mem_sdiff.mp (R.w ⟨i.val,h⟩).property).2
    have pc := (coreMem.mp (Finset.mem_sdiff.mp (R.w ⟨i.val,h⟩).property).1).1
    exact ⟨fun eq => outside (Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,eq ▸ (Finset.mem_filter.mp (I.taggedP p hp)).2⟩),
      memUnused.mp (Finset.mem_sdiff.mp T.frame.dest).1 _⟩
  · exact ⟨(memUnused.mp (R.unused _) _).symm,R.spareNe _⟩
end Cached8101.SevenTenProjection
#print axioms Cached8101.SevenTenProjection.coordinates
