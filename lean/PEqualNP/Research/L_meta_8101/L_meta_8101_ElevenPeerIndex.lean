import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenSevenPair
import PEqualNP.Research.L_meta_8101.L_meta_8101_PeerSevenDiagram
namespace Cached8101.PeerSeven
open SixCore (core coreMem taggedInCore)
open Restricted
set_option maxHeartbeats 1500000
attribute [local irreducible] core near vertices tagged
private theorem namedPair {α : Type} [LinearOrder α] (D : Finset α) (four : D.card=4)
    {u v} (um : u∈D) (vm : v∈D) (uv : u≠v) :
    ∃ e : Fin 4 ≃ ↥D, (e 0).val=u ∧ (e 1).val=v := by
  classical
  let E := (D.orderIsoOfFin four).toEquiv
  let x := E.symm ⟨u,um⟩
  let y := E.symm ⟨v,vm⟩
  let G := Equiv.swap (0:Fin 4) x
  let b := G.symm y
  have gz : G 0=x := Equiv.swap_apply_left _ _
  have bn : b≠0 := by
    intro eq
    have h : y=x := (G.apply_symm_apply y).symm.trans ((congrArg G eq).trans gz)
    exact uv (congrArg Subtype.val (E.symm.injective h.symm))
  refine ⟨((Equiv.swap 1 b).trans G).trans E,?_,?_⟩
  · change (E (G (Equiv.swap 1 b 0))).val=u
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 4)≠1) bn.symm,gz]
    exact congrArg Subtype.val (E.apply_symm_apply _)
  · change (E (G (Equiv.swap 1 b 1))).val=v
    rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val ((congrArg E (G.apply_symm_apply y)).trans (E.apply_symm_apply _))

structure Indices (K : Candidate) (f : V → OperandId 20) (c : Bool) (L : ElevenLoads K f c) (H : PeerPair K f c) where
  p : P→V
  m : Fin 7→V
  w : Fin 4 ≃ ↥(core K.A K.B c \ tagged f c)
  z : Fin 2→OperandId 20
  point : ∀i : P,p i∈core K.A K.B (!c)
  injP : Function.Injective p
  taggedP : ∀(i : P) (h : i.val<7),p i∈tagged f (!c)
  taggedM : ∀i : Fin 7,m i∈tagged f c
  partner : ∀i : Fin 7, f (m i)=f (p ⟨i.val,by omega⟩)
  named0 : (w 0).val=H.u
  named1 : (w 1).val=H.v
  unused : ∀i,z i∈unusedSigns f
  spareNe : ∀i,z i≠L.frame.j
  injZ : Function.Injective z
  allZ : ∀s∈secondary K f c L.frame.j,∃ i,z i=s

theorem indexPeer (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : (paired f).card=7)
    {c} (a : (core K.A K.B c).card=11) (b : (core K.A K.B (!c)).card=8)
    (L : ElevenLoads K f c) (H : PeerPair K f c) : Nonempty (Indices K f c L H) := by
  classical
  let D := core K.A K.B (!c)
  let T := tagged f (!c)
  let X := D\T
  have tags := taggedCount ho (!c)
  have four : (core K.A K.B c \ tagged f c).card=4 := by
    rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,seven]
  obtain ⟨W,w0,w1⟩ := namedPair _ four H.first H.second H.apart
  let E := T.orderIsoOfFin (tags.trans seven)
  have size : X.card=1 := by rw [show X=D\T from rfl,Finset.card_sdiff_of_subset (taggedInCore ho pref (!c)),show D.card=8 from b,show T.card=7 from tags.trans seven]
  obtain ⟨last,hm⟩ := Finset.card_pos.mp (show 0<X.card by omega)
  let p (i : P) := if h : i.val<7 then (E ⟨i.val,h⟩).val else last
  let m (i : Fin 7) := (tagPartner ho (E i).property).choose
  have ms (i : Fin 7) := (tagPartner ho (E i).property).choose_spec
  let Q := secondary K f c L.frame.j
  let F := (unusedSigns f).erase L.frame.j
  have sub : Q⊆F := by
    intro s sm; obtain ⟨sj,sf⟩ := Finset.mem_erase.mp sm
    exact Finset.mem_erase.mpr ⟨sj,(Finset.mem_sdiff.mp sf).1⟩
  have qsz := secondaryCount K ho L.frame
  have pure := purityFloorBound K ho pref tight c
  rw [seven,a] at pure
  change 2≤(pureSigns K f c).card at pure
  have holes : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have fc := Finset.card_erase_add_one (Finset.mem_sdiff.mp L.frame.dest).1
  obtain ⟨Z,qz,zf,zc⟩ := Finset.exists_subsuperset_card_eq sub (show Q.card≤2 by change Q.card + _ + 3 = _ at qsz; omega)
    (show 2≤F.card by change F.card+1=_ at fc; omega)
  let z : Fin 2 ≃ ↥Z := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using zc)).symm
  refine ⟨⟨p,m,W,fun i => (z i).val,?_,?_,?_,?_,?_,w0,w1,?_,?_,?_,?_⟩⟩
  · intro i; dsimp only [p]; split
    · exact taggedInCore ho pref (!c) (E _).property
    · exact (Finset.mem_sdiff.mp hm).1
  · intro i j eq
    dsimp only [p] at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (fun x : Fin 7 => x.val) (E.injective (Subtype.ext eq)))
    · exact ((Finset.mem_sdiff.mp hm).2 (eq ▸ (E _).property)).elim
    · exact ((Finset.mem_sdiff.mp hm).2 (eq.symm ▸ (E _).property)).elim
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  · intro i hi; simpa only [p,dif_pos hi] using (E ⟨i.val,hi⟩).property
  · intro i
    have mc := (ms i).1
    have mt : m i∈tagged f (!(!c)) := by
      have tg := (E i).property
      change (E i).val∈tagged f (!c) at tg
      unfold tagged at tg ⊢
      exact Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,(ms i).2.1 ▸ (Finset.mem_filter.mp tg).2⟩
    simpa only [Bool.not_not] using mt
  · intro i; simpa only [p,dif_pos i.isLt] using (ms i).2.1
  · intro i; exact (Finset.mem_erase.mp (zf (z i).property)).2
  · intro i; exact (Finset.mem_erase.mp (zf (z i).property)).1
  · intro i j eq; exact z.injective (Subtype.ext eq)
  · intro s sm
    exact ⟨z.symm ⟨s,qz sm⟩,congrArg Subtype.val (z.apply_symm_apply _)⟩
end Cached8101.PeerSeven
#print axioms Cached8101.PeerSeven.indexPeer
