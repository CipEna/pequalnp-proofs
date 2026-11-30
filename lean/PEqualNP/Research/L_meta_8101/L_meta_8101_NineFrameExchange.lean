import PEqualNP.Research.L_meta_8101.L_meta_8101_NineMixedRestrictions
import PEqualNP.Research.L_meta_8101.L_meta_8101_OwnerSaturation
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near

theorem frameAfterSwap (K : Candidate) {f g : V → OperandId 20} {j h c p}
    (fr : Frame K f c j h) (swap : unusedSigns g = insert (f p) ((unusedSigns f).erase h)) : Frame K g c j (f p) := by
  classical
  have ju := (Finset.mem_filter.mp fr.jp).1
  have keep : j ∈ unusedSigns g := swap ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fr.diff,ju⟩)
  refine ⟨Finset.mem_filter.mpr ⟨keep,(Finset.mem_filter.mp fr.jp).2⟩,
    swap ▸ Finset.mem_insert_self _ _,(memUnused.mp ju p).symm,?_⟩
  intro s sf
  obtain ⟨su,impure⟩ := Finset.mem_sdiff.mp sf
  by_cases eq : s = f p
  · exact .inr eq
  have er := Finset.mem_erase.mp ((Finset.mem_insert.mp (swap ▸ su)).resolve_left eq)
  have old : s ∈ freeFor K f c := Finset.mem_sdiff.mpr ⟨er.2,fun pure =>
    impure (Finset.mem_filter.mpr ⟨su,(Finset.mem_filter.mp pure).2⟩)⟩
  exact .inl ((fr.free s old).resolve_right er.1)

theorem twoColorPair (K : Candidate) {c i p q}
    (pd : p ∈ core K.A K.B c) (qd : q ∈ core K.A K.B (!c))
    (pi : p ∈ vertices K.A K.B i) (qi : q ∈ vertices K.A K.B i)
    (small : (sector K c i).card ≤ 1) (big : (sector K (!c) i).card ≤ 1) :
    vertices K.A K.B i = {p,q} := by
  classical
  ext w
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro wi
    by_cases wc : color w = c
    · exact .inl (Finset.card_le_one.mp small _ (Finset.mem_inter.mpr ⟨wi,mem_sameColor.mpr wc⟩) _
        (Finset.mem_inter.mpr ⟨pi,mem_sameColor.mpr (coreMem.mp pd).1⟩))
    · exact .inr (Finset.card_le_one.mp big _ (Finset.mem_inter.mpr ⟨wi,mem_sameColor.mpr (boolOpposite (Ne.symm wc))⟩) _
        (Finset.mem_inter.mpr ⟨qi,mem_sameColor.mpr (coreMem.mp qd).1⟩))
  · exact fun ew => ew.elim (fun e => e ▸ pi) (fun e => e ▸ qi)

def NormalNineTen (K : Candidate) (c : Bool) : Prop :=
  ∃ (g : V → OperandId 20) (j k h : OperandId 20) (p q : V), (∀ v, Owns K.A K.B v (g v)) ∧ PrefersSingles K.A K.B g ∧
    (paired g).card = 5 ∧ Frame K g c j h ∧ Frame K g (!c) k h ∧
    p ∈ core K.A K.B c ∧ q ∈ core K.A K.B (!c) ∧ vertices K.A K.B h = {p,q}

theorem normalizeNineTen (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) {c j k h}
    (fr : Frame K f c j h) (fo : Frame K f (!c) k h) (small : (core K.A K.B c).card = 9)
    (big : (core K.A K.B (!c)).card = 10) :
    Disjoint (core K.A K.B c) (vertices K.A K.B h) ∨ NormalNineTen K c := by
  classical
  by_cases sep : Disjoint (core K.A K.B c) (vertices K.A K.B h)
  · exact .inl sep
  right
  obtain ⟨p,pd,ph⟩ := Finset.not_disjoint_iff.mp sep
  have opp : (core K.A K.B (!(!c))).card ≤ 9 := by rw [Bool.not_not,small]
  have one := tenOppositeWidthOne K ho pref five fo big.ge opp
  simp only [Bool.not_not] at one
  have pc := (coreMem.mp pd).1
  have op : Owns K.A K.B p h := ⟨ph,fun w wh wc => Finset.card_le_one.mp one _
    (Finset.mem_inter.mpr ⟨wh,mem_sameColor.mpr (wc.trans pc)⟩) _ (Finset.mem_inter.mpr ⟨ph,mem_sameColor.mpr pc⟩)⟩
  by_cases thin : (sector K (!c) h).card ≤ 1
  · obtain ⟨q,qd,qh⟩ := Finset.not_disjoint_iff.mp (mustUseThird K ho pref five fo (by omega) opp)
    exact ⟨f,j,k,h,p,q,ho,pref,five,fr,fo,pd,qd,twoColorPair K pd qd ph qh one thin⟩
  have notTag : p ∉ tagged f c := fun pt => fiveTagCannotOwnUnused K ho pref five pt (memUnused.mp fr.hu) op
  obtain ⟨g,go,gp,eq,swap⟩ := swapUnpaired K ho pref pd notTag fr.hu op
  have newFive := eq.trans five
  have newSmall := frameAfterSwap K fr swap
  have newBig := frameAfterSwap K fo swap
  obtain ⟨q,qd,qi⟩ := Finset.not_disjoint_iff.mp (mustUseThird K go gp newFive newBig (by omega) opp)
  have narrow := (nineExceptionalData K ho pref five fr small pd ph (by omega)).1.le
  have ps : (sector K c (f p)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    have each (x) (hx : x ∈ sector K c (f p)) : x = p :=
      (ho p).2 x (Finset.mem_inter.mp hx).1 ((mem_sameColor.mp (Finset.mem_inter.mp hx).2).trans pc.symm)
    exact (each v hv).trans (each w hw).symm
  exact ⟨g,j,k,f p,p,q,go,gp,newFive,newSmall,newBig,pd,qd,twoColorPair K pd qd (ho p).1 qi ps narrow⟩
end Cached8101.Restricted
#print axioms Cached8101.Restricted.normalizeNineTen
