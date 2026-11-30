import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenSixPeers
import PEqualNP.Research.L_meta_8101.L_meta_8101_PeerSixDiagram
namespace Cached8101.PeerSix
open SixCore (core coreMem taggedInCore)
open Restricted
set_option maxHeartbeats 1500000
attribute [local irreducible] core near vertices tagged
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


private theorem namedPair {α : Type} [LinearOrder α] (D : Finset α) (four : D.card=5)
    {u v} (um : u∈D) (vm : v∈D) (uv : u≠v) :
    ∃ e : Fin 5 ≃ ↥D, (e 0).val=u ∧ (e 1).val=v := by
  classical
  let E := (D.orderIsoOfFin four).toEquiv
  let x := E.symm ⟨u,um⟩
  let y := E.symm ⟨v,vm⟩
  let G := Equiv.swap (0:Fin 5) x
  let b := G.symm y
  have gz : G 0=x := Equiv.swap_apply_left _ _
  have bn : b≠0 := by
    intro eq
    have h : y=x := (G.apply_symm_apply y).symm.trans ((congrArg G eq).trans gz)
    exact uv (congrArg Subtype.val (E.symm.injective h.symm))
  refine ⟨((Equiv.swap 1 b).trans G).trans E,?_,?_⟩
  · change (E (G (Equiv.swap 1 b 0))).val=u
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5)≠1) bn.symm,gz]
    exact congrArg Subtype.val (E.apply_symm_apply _)
  · change (E (G (Equiv.swap 1 b 1))).val=v
    rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val ((congrArg E (G.apply_symm_apply y)).trans (E.apply_symm_apply _))

structure Indices (K : Candidate) (f : V → OperandId 20) (c : Bool) (L : ElevenLoads K f c) (H : SixPeers K f c) where
  p : P→V
  m : Fin 6→V
  w : Fin 5 ≃ ↥(core K.A K.B c \ tagged f c)
  z : Fin 1→OperandId 20
  point : ∀i : P,p i∈core K.A K.B (!c)
  injP : Function.Injective p
  taggedP : ∀(i : P) (h : i.val<6),p i∈tagged f (!c)
  taggedM : ∀i : Fin 6,m i∈tagged f c
  partner : ∀i : Fin 6, f (m i)=f (p ⟨i.val,by omega⟩)
  order : Monotone (fun i : Fin 6 => score (fun u : Fin 5 => decide (p ⟨i.val,by omega⟩∈vertices K.A K.B (f (w u).val))))
  named0 : (w 0).val=H.u
  named1 : (w 1).val=H.v
  unused : ∀i,z i∈unusedSigns f
  spareNe : ∀i,z i≠L.frame.j
  injZ : Function.Injective z
  allZ : ∀s∈secondary K f c L.frame.j,∃ i,z i=s

theorem indexPeer (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (six : (paired f).card=6)
    {c} (a : (core K.A K.B c).card=11) (b : (core K.A K.B (!c)).card=8)
    (L : ElevenLoads K f c) (H : SixPeers K f c) : Nonempty (Indices K f c L H) := by
  classical
  let D := core K.A K.B (!c)
  let T := tagged f (!c)
  let X := D\T
  have tags := taggedCount ho (!c)
  have four : (core K.A K.B c \ tagged f c).card=5 := by
    rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,six]
  obtain ⟨W,w0,w1⟩ := namedPair _ four H.first H.second H.apart
  let key (p : V) := score (fun u : Fin 5 => decide (p∈vertices K.A K.B (f (W u).val)))
  obtain ⟨E,sortE⟩ := sortedSubset T (tags.trans six) key
  have size : X.card=2 := by rw [show X=D\T from rfl,Finset.card_sdiff_of_subset (taggedInCore ho pref (!c)),show D.card=8 from b,show T.card=6 from tags.trans six]
  let X2 := X.orderIsoOfFin size
  let p (i : P) := if h : i.val<6 then (E ⟨i.val,h⟩).val else (X2 ⟨i.val-6,by have := i.isLt; omega⟩).val
  let m (i : Fin 6) := (tagPartner ho (E i).property).choose
  have ms (i : Fin 6) := (tagPartner ho (E i).property).choose_spec
  let Q := secondary K f c L.frame.j
  let F := (unusedSigns f).erase L.frame.j
  have sub : Q⊆F := by
    intro s sm; obtain ⟨sj,sf⟩ := Finset.mem_erase.mp sm
    exact Finset.mem_erase.mpr ⟨sj,(Finset.mem_sdiff.mp sf).1⟩
  have qsz := secondaryCount K ho L.frame
  have pure := purityFloorBound K ho pref tight c
  rw [six,a] at pure
  change 2≤(pureSigns K f c).card at pure
  have holes : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have fc := Finset.card_erase_add_one (Finset.mem_sdiff.mp L.frame.dest).1
  obtain ⟨Z,qz,zf,zc⟩ := Finset.exists_subsuperset_card_eq sub (show Q.card≤1 by change Q.card + _ + 3 = _ at qsz; omega)
    (show 1≤F.card by change F.card+1=_ at fc; omega)
  let z : Fin 1 ≃ ↥Z := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using zc)).symm
  refine ⟨⟨p,m,W,fun i => (z i).val,?_,?_,?_,?_,?_,?_,w0,w1,?_,?_,?_,?_⟩⟩
  · intro i; dsimp only [p]; split
    · exact taggedInCore ho pref (!c) (E _).property
    · exact (Finset.mem_sdiff.mp (X2 _).property).1
  · intro i j eq
    dsimp only [p] at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (fun x : Fin 6 => x.val) (E.injective (Subtype.ext eq)))
    · exact ((Finset.mem_sdiff.mp (X2 _).property).2 (eq ▸ (E _).property)).elim
    · exact ((Finset.mem_sdiff.mp (X2 _).property).2 (eq.symm ▸ (E _).property)).elim
    · have h := congrArg (fun x : Fin 2 => x.val) (X2.injective (Subtype.ext eq))
      exact Fin.ext (by simp only at h; omega)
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
  · intro i j ij
    simpa only [key,p,dif_pos i.isLt,dif_pos j.isLt] using sortE ij
  · intro i; exact (Finset.mem_erase.mp (zf (z i).property)).2
  · intro i; exact (Finset.mem_erase.mp (zf (z i).property)).1
  · intro i j eq; exact z.injective (Subtype.ext eq)
  · intro s sm
    exact ⟨z.symm ⟨s,qz sm⟩,congrArg Subtype.val (z.apply_symm_apply _)⟩
end Cached8101.PeerSix
#print axioms Cached8101.PeerSix.indexPeer
