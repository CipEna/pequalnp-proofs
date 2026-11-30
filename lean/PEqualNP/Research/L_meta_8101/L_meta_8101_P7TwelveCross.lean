import PEqualNP.Research.L_meta_8101.L_meta_8101_P7ExtremalSpare
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near
set_option maxHeartbeats 600000
theorem countHigh (A B : Finset V) (n : Nat) (profile : ∀y∈B,degree A y=n ∨ degree A y=n+1) :
    edges A B=B.card*n+(B.filter fun y => degree A y=n+1).card := by
  classical
  have point (y) (ym : y∈B) : degree A y=n+(if degree A y=n+1 then 1 else 0) := by
    rcases profile y ym with h|h <;> simp [h]
  rw [edges,Finset.sum_congr rfl point,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_filter]

/-- Twelve crossing incidences on real (10,9) cores are incompatible
with a single pure sign on the ten-point shore. -/
theorem twelveNeedsTwo (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B (!c)).card=10) (b : (core K.A K.B c).card=9)
    (eq : edges (core K.A K.B (!c)) (core K.A K.B c)=12) :
    2≤(pureSigns K f (!c)).card := by
  classical
  let A := core K.A K.B (!c)
  let B := core K.A K.B c
  let R := sameColor c \ B
  let H := fourPoints A c
  have ap : A⊆sameColor (!c) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp' : B⊆sameColor (!(!c)) := by simpa only [Bool.not_not] using bp
  obtain ⟨inside,outside⟩ := tenAgainstNine ap bp' a b eq
  simp only [Bool.not_not] at outside
  have tot : edges A (sameColor c)=5*A.card := by simpa only [Bool.not_not] using total ap
  have es : edges A R+edges A B=5*A.card := (Finset.sum_sdiff bp).trans tot
  have rs : R.card+B.card=21 := (Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have doubles := countHigh A B 1 inside
  have fours := countHigh A R 3 outside
  change A.card=10 at a; change B.card=9 at b; change edges A B=12 at eq
  have fourSet : fourLines A c=R.filter (fun y => degree A y=4) := by
    ext y
    constructor
    · intro h; obtain ⟨yc,d⟩ := Finset.mem_filter.mp h
      have out : y∉B := fun ym => by have t := inside y ym; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨yc,out⟩,d⟩
    · intro h; obtain ⟨yr,d⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp yr).1,d⟩
  have two : (fourLines A c).card=2 := by rw [fourSet]; change edges A R=R.card*3+(R.filter fun y => degree A y=4).card at fours; omega
  have fourSize : H.card≤8 := by
    have h := Finset.card_biUnion_le_card_mul (fourLines A c) (fun y => near y ∩ A) 4
      (fun y ym => (intersections _ _).le.trans (Finset.mem_filter.mp ym).2.le)
    change H.card≤_ at h
    rw [two] at h; exact h
  have cap (y) (yc : color y=c) : degree A y≤4 := by
    by_cases ym : y∈B
    · have bound := inside y ym; omega
    · have bound := outside y (Finset.mem_sdiff.mpr ⟨mem_sameColor.mpr yc,ym⟩); omega
  have ppos : 0<(pureSigns K f (!c)).card := by
    obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<A.card by omega)
    obtain ⟨s,sm,_⟩ := corePureSign K ho pm
    exact Finset.card_pos.mpr ⟨s,sm⟩
  by_contra! small
  obtain ⟨fr⟩ := NineAxes.frameOfPure K ho (show (pureSigns K f (!c)).card=1 by omega)
  let T := tagged f c
  let L := T.filter fun y => degree A y=1
  let D := B.filter fun y => degree A y=2
  have cov : T⊆L ∪ D := by
    intro y ym
    have yb := taggedInCore ho pref c ym
    rcases inside y yb with one|two
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ym,one⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨yb,two⟩)
  have count : 3≤L.card := by
    have lim := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
    change edges A B=B.card*1+D.card at doubles
    have k : T.card=(paired f).card := taggedCount ho c
    have six := allAtLeastSix K ho pref
    omega
  have mate (y : ↥L) : ∃p∈tagged f (!c), f p=f y := by
    have yt : y.val∈T := (Finset.mem_filter.mp y.property).1
    obtain ⟨p,pc,py,_⟩ := tagPartner ho yt
    exact ⟨p,Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,py ▸ (Finset.mem_filter.mp yt).2⟩,py⟩
  choose m mt matchSign using mate
  have off (y : ↥L) : 8≤H.card ∧ m y∉H := by
    have yt : y.val∈T := (Finset.mem_filter.mp y.property).1
    have yc : color y.val=c := mem_sameColor.mp (Finset.mem_filter.mp yt).1
    exact missesFour K ho pref fr (mt y) yc (matchSign y).symm a (Finset.mem_filter.mp y.property).2 cap fourSize
  obtain ⟨y,ym⟩ := Finset.card_pos.mp (show 0<L.card by omega)
  have exactSize := (off ⟨y,ym⟩).1
  let img (y : ↥L) : ↥(A \ H) := ⟨m y,Finset.mem_sdiff.mpr ⟨taggedInCore ho pref (!c) (mt y),(off y).2⟩⟩
  have inj : Function.Injective img := by
    intro u v e
    have same : m u=m v := congrArg Subtype.val e
    have col (w : ↥L) : color w.val=c := mem_sameColor.mp (Finset.mem_filter.mp (show w.val∈T from (Finset.mem_filter.mp w.property).1)).1
    exact Subtype.ext (sameOwnerInjective ho ((col u).trans (col v).symm) ((matchSign u).symm.trans ((congrArg f same).trans (matchSign v))))
  have capacity := Fintype.card_le_of_injective img inj
  simp only [Fintype.card_coe] at capacity
  have sub : H⊆A := by
    intro p pm; obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp pm
    exact (Finset.mem_inter.mp h).2
  rw [Finset.card_sdiff_of_subset sub] at capacity
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.twelveNeedsTwo

