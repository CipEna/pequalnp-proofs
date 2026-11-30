import PEqualNP.Research.L_meta_8101.L_meta_8101_P9ExteriorBudget
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Thirteen
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ElevenLive
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 700000

/-- The usable opposite labels and the geometric cost of losing external spares share the same budget. -/
theorem paletteBudget (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    {g d : Nat} (cap : ∀y,color y=c → degree (core K.A K.B (!c)) y≤g)
    (inside : ∀y∈core K.A K.B c,degree (core K.A K.B (!c)) y≤d)
    {m} (mt : m∈tagged f c) :
    ((pureSigns K f (!c)).card=1 →
      ∃e : Nat,e≤2 ∧ (liveLabels K f c).card+3+e≤(paired f).card ∧
        (core K.A K.B (!c)).card≤1+degree (core K.A K.B (!c)) m+(2-e)*d+e*g) ∧
    ((pureSigns K f (!c)).card≠1 → (liveLabels K f c).card+4≤(paired f).card) := by
  obtain ⟨p,pc,pm,_⟩:=tagPartner ho mt
  have pt : p∈tagged f (!c):=Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,pm ▸ (Finset.mem_filter.mp mt).2⟩
  have mc:=mem_sameColor.mp (Finset.mem_filter.mp mt).1
  have parts:=freePartition K f c
  have holes : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  constructor
  · intro h
    obtain ⟨fr⟩:=NineAxes.frameOfPure K ho h
    obtain ⟨e,el,l,d⟩:=exteriorBudget K ho pref fr pt mc pm.symm cap inside
    exact ⟨e,el,by omega,d⟩
  · intro h
    obtain ⟨s,sm,_⟩:=corePureSign K ho (taggedInCore ho pref (!c) pt)
    have pos:=Finset.card_pos.mpr ⟨s,sm⟩
    have count:=Finset.card_le_card (show liveLabels K f c⊆freeFor K f c from Finset.filter_subset _ _)
    omega

/-- Both palettes shrink at thirteen crossings. The one facing a nine-point shore with a unique pure sign loses one more label. -/
theorem thirteenLabels (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) :
    (liveLabels K f c).card+4≤(paired f).card ∧ (liveLabels K f (!c)).card+4≤(paired f).card ∧
    ((pureSigns K f c).card=1 → (liveLabels K f (!c)).card+5≤(paired f).card) := by
  classical
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  change A.card=9 at a; change B.card=10 at b; change edges A B=13 at e
  have z:=thirteenProfile ap bp a b e
  have six:=allAtLeastSix K ho pref
  have ml : ∃m∈tagged f (!c),degree A m≤1 := by
    by_contra! hn
    have sub : tagged f (!c)⊆B.filter (fun m => degree A m=2) := by
      intro m mt
      have mb:=taggedInCore ho pref (!c) mt
      have both:=z.inside m mb
      exact Finset.mem_filter.mpr ⟨mb,by have h:=hn m mt; omega⟩
    have l:=Finset.card_le_card sub
    change (tagged f (!c)).card≤frequency A B 2 at l
    rw [taggedCount ho] at l
    have h:=z.double; omega
  obtain ⟨m,mt,ml⟩:=ml
  have cap (y) (yc : color y=(!c)) : degree A y≤4 := by
    by_cases ym : y∈B
    · exact (z.inside _ ym).trans (by decide)
    · exact (z.outside _ (Finset.mem_sdiff.mpr ⟨mem_sameColor.mpr yc,ym⟩)).2
  have opp := paletteBudget K ho pref (c:=!c) (g:=4) (d:=2)
    (by simpa only [Bool.not_not] using cap) (by simpa only [Bool.not_not] using z.inside) mt
  simp only [Bool.not_not] at opp
  have one (hp : (pureSigns K f c).card=1) : (liveLabels K f (!c)).card+5≤(paired f).card := by
    obtain ⟨n,hn,hs,hw⟩:=opp.1 hp
    change A.card≤1+degree A m+(2-n)*2+n*4 at hw
    omega
  have lp : ∃p∈tagged f c,degree B p≤2 := by
    by_contra! hn
    have h:=Finset.sum_le_sum (s:=tagged f c) (fun p pt => (show 3≤degree B p from hn p pt))
    rw [Finset.sum_const,smul_eq_mul,taggedCount ho] at h
    have lim:=edgesMono (Finset.Subset.refl B) (taggedInCore ho pref c)
    change _≤edges B (tagged f c) at h
    change edges B (tagged f c)≤edges B A at lim
    rw [symmetric B A,e] at lim; omega
  obtain ⟨p,pt,lp⟩:=lp
  have inside (x) (xs : x∈A) : degree B x≤3 := by
    have tab:=selectedDegree bp (by simpa only [Bool.not_not] using ap) xs
    rw [symmetric B A,e,b,a] at tab
    exact (by decide : ∀i : Fin 6,admissibleDegree 10 9 13 i.val=true → i.val≤3)
      ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ tab
  have lim:=paletteBudget K ho pref (g:=5) (d:=3) (fun y _ => maxDegree _ y) inside pt
  refine ⟨?_,?_,one⟩
  · by_cases hp : (pureSigns K f (!c)).card=1
    · obtain ⟨n,hn,hs,hw⟩:=lim.1 hp
      change B.card≤1+degree B p+(2-n)*3+n*5 at hw
      omega
    · exact lim.2 hp
  · by_cases hp : (pureSigns K f c).card=1
    · have h:=one hp; omega
    · exact opp.2 hp
end Cached8101.Cross
#print axioms Cached8101.Cross.paletteBudget
#print axioms Cached8101.Cross.thirteenLabels
