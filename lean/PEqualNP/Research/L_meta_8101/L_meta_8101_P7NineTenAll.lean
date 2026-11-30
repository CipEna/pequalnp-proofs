import PEqualNP.Research.L_meta_8101.L_meta_8101_P7ResidualLines
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7Histograms
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near
set_option maxHeartbeats 650000
/-- A nine-by-nine core pair having
ten crossings needs two pure signs on each shore. -/
theorem tenNeedsTwoAll (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B (!c)).card=9) (b : (core K.A K.B c).card=9)
    (eq : edges (core K.A K.B (!c)) (core K.A K.B c)=10) :
    2≤(pureSigns K f (!c)).card := by
  classical
  let A := core K.A K.B (!c)
  let B := core K.A K.B c
  let R := sameColor c \ B
  let D := B.filter fun y => degree A y=2
  let T := tagged f c
  let L := T \ D
  let F := fourLines A c
  change A.card=9 at a; change B.card=9 at b; change edges A B=10 at eq
  have ap : A⊆sameColor (!c) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp' : B⊆sameColor (!(!c)) := by simpa only [Bool.not_not] using bp
  have capI (y) (ym : y∈B) : degree A y≤2 := by
    have test : ∀d : Fin 6,admissibleDegree 9 9 10 d.val=true → d.val≤2 := by decide
    exact test ⟨_,Nat.lt_succ_of_le (maxDegree A y)⟩ (by simpa only [a,b,eq] using selectedDegree ap bp' ym)
  have cap (y) (yc : color y=c) : degree A y≤3+1 := by
    by_cases ym : y∈B
    · exact (capI _ ym).trans (by decide)
    · have yr : y∈sameColor (!(!c)) \ B := Finset.mem_sdiff.mpr ⟨mem_sameColor.mpr (by simpa only [Bool.not_not] using yc),ym⟩
      have test : ∀d : Fin 6,admissibleDegree 9 12 35 d.val=true → d.val≤4 := by decide
      exact test ⟨_,Nat.lt_succ_of_le (maxDegree A y)⟩ (by simpa only [a,b,eq] using exteriorDegree ap bp' yr)
  have fourSet : F=R.filter (fun y => degree A y=4) := by
    ext y
    constructor
    · intro h
      obtain ⟨yc,d⟩ := Finset.mem_filter.mp h
      have out : y∉B := fun ym => by have lim := capI _ ym; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨yc,out⟩,d⟩
    · intro h; obtain ⟨yr,d⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp yr).1,d⟩
  have hist := nineTenHistogram ap bp' a b eq
  simp only [Bool.not_not] at hist
  have sizes : F.card≤1 ∧ D.card+F.card=2 := by
    rw [fourSet]
    change frequency A R 4≤1 ∧ frequency A B 2+frequency A R 4=2
    change _ ∨ _ at hist
    rcases hist with h|h
    · have x : frequency A R 4=1 := h.2.2.2.2.2
      have y : frequency A B 2=1 := h.2.2.1
      omega
    · have x : frequency A R 4=0 := h.2.2.2.2.2
      have y : frequency A B 2=2 := h.2.2.1
      omega
  have k := allAtLeastSix K ho pref
  have tk : T.card=(paired f).card := taggedCount ho c
  have cut := Finset.card_sdiff_add_card_inter T D
  change L.card+(T ∩ D).card=T.card at cut
  have ov := Finset.card_le_card (Finset.inter_subset_right : T ∩ D⊆D)
  have ln : 0<L.card := by omega
  have ppos : 0<(pureSigns K f (!c)).card := by
    obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<A.card by change A.card=9 at a; omega)
    obtain ⟨s,sm,_⟩ := corePureSign K ho pm
    exact Finset.card_pos.mpr ⟨s,sm⟩
  by_contra! small
  obtain ⟨fr⟩ := NineAxes.frameOfPure K ho (show (pureSigns K f (!c)).card=1 by omega)
  have mate (y : ↥L) : ∃p∈tagged f (!c), f p=f y := by
    have yt : y.val∈T := (Finset.mem_sdiff.mp y.property).1
    obtain ⟨p,pc,py,_⟩ := tagPartner ho yt
    exact ⟨p,Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,py ▸ (Finset.mem_filter.mp yt).2⟩,py⟩
  choose m mt matchSign using mate
  have col (y : ↥L) : color y.val=c := mem_sameColor.mp (Finset.mem_filter.mp (show y.val∈T from (Finset.mem_sdiff.mp y.property).1)).1
  have peak (y : ↥L) : ∃u∈F,m y∉near u := by
    have yb := taggedInCore ho pref c (show y.val∈T from (Finset.mem_sdiff.mp y.property).1)
    have up := capI _ yb
    have nd : degree A y.val≠2 := fun hit => (Finset.mem_sdiff.mp y.property).2 (Finset.mem_filter.mpr ⟨yb,hit⟩)
    have lt : 1+degree A y.val+2*3<A.card := by change A.card=9 at a; omega
    obtain ⟨u,uc,ud,miss⟩ := peakAvoidance K ho pref fr (mt y) (col y) (matchSign y).symm 3 cap lt
    exact ⟨u,Finset.mem_filter.mpr ⟨mem_sameColor.mpr uc,ud⟩,miss⟩
  obtain ⟨y,ym⟩ := Finset.card_pos.mp ln
  obtain ⟨u,um,_⟩ := peak ⟨y,ym⟩
  have fs := Finset.card_pos.mpr (show F.Nonempty from ⟨u,um⟩)
  have uni := Finset.card_le_one.mp sizes.1
  let img (y : ↥L) : ↥(A \ (near u ∩ A)) := ⟨m y,Finset.mem_sdiff.mpr ⟨taggedInCore ho pref (!c) (mt y),by
    obtain ⟨v,vm,miss⟩ := peak y
    have eqv := uni v vm u um
    exact fun h => miss (eqv ▸ (Finset.mem_inter.mp h).1)⟩⟩
  have inj : Function.Injective img := by
    intro x z e
    have same : m x=m z := congrArg Subtype.val e
    exact Subtype.ext (sameOwnerInjective ho ((col x).trans (col z).symm) ((matchSign x).symm.trans ((congrArg f same).trans (matchSign z))))
  let S := A \ (near u ∩ A)
  have four : degree A u=4 := (Finset.mem_filter.mp um).2
  have ssize : S.card=5 := by dsimp only [S]; rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,intersections,a,four]
  have cardEq : Fintype.card ↥L=Fintype.card ↥S := by
    simp only [Fintype.card_coe]
    have lim := Fintype.card_le_of_injective img inj
    simp only [Fintype.card_coe] at lim
    change L.card≤S.card at lim
    omega
  have onto : Function.Surjective img := ((Fintype.bijective_iff_injective_and_card img).mpr ⟨inj,cardEq⟩).2
  obtain ⟨p,pm,always⟩ := fivePencils S ssize
  obtain ⟨w,hw⟩ := onto ⟨p,pm⟩
  have mw : m w=p := congrArg Subtype.val hw
  have yw : w.val∈B := taggedInCore ho pref c (show w.val∈T from (Finset.mem_sdiff.mp w.property).1)
  have le := capI _ yw
  have nd : degree A w.val≠2 := fun hit => (Finset.mem_sdiff.mp w.property).2 (Finset.mem_filter.mpr ⟨yw,hit⟩)
  have unik (v) (vc : color v=c) (d : degree A v=4) : v=u :=
    uni v (Finset.mem_filter.mpr ⟨mem_sameColor.mpr vc,d⟩) u um
  have miss : m w∉near u := fun h => (Finset.mem_sdiff.mp (img w).property).2 (Finset.mem_inter.mpr ⟨h,taggedInCore ho pref (!c) (mt w)⟩)
  obtain ⟨v,three,avoid⟩ := residualThree K ho pref fr (mt w) (col w) (matchSign w).symm a
    (by change degree A w.val≤1; omega) cap unik four miss
  exact avoid (mw ▸ always v three)
end Cached8101.Cross
#print axioms Cached8101.Cross.tenNeedsTwoAll
