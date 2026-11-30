import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairOrdering
import PEqualNP.Research.L_meta_8101.L_meta_8101_AllTaggedFourRoutes
namespace Cached8101.CorePair
open SixCore (core taggedInCore)
attribute [local irreducible] core tagged pureSigns unusedSigns
abbrev EightSquare : Shape := ⟨8,0,0⟩

theorem eightAllTagged (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (sk : (paired f).card = 8)
    {c} (aa : (core K.A K.B c).card=8) (bb : (core K.A K.B (!c)).card=8) :
    ∀ d, core K.A K.B d = tagged f d := by
  intro d
  apply (Finset.eq_of_subset_of_card_le (taggedInCore ho pref d) ?_).symm
  rw [taggedCount ho d,sk]
  by_cases dc : d = c
  · exact dc ▸ aa.le
  · exact (boolOpposite (Ne.symm dc)) ▸ bb.le

theorem injectiveUnused {K : Candidate} {f : V → OperandId 20} {c} (I : Index K f c EightSquare)
    (ho : ∀ v, Owns K.A K.B v (f v)) (sk : (paired f).card=8) :
    Set.InjOn I.label (Finset.range 6 : Finset Nat) := by
  classical
  have all : unusedSigns f ⊆ (Finset.range 6).image I.label := by
    intro s su
    obtain ⟨r,hr,e⟩ := I.unused s su
    exact Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,e⟩
  have low := Finset.card_le_card all
  have count : (unusedSigns f).card+2=(paired f).card := by simpa only [unusedSigns] using sharedUnusedCount ho
  apply Finset.injOn_of_card_image_eq
  have up : ((Finset.range 6).image I.label).card ≤ (Finset.range 6).card := Finset.card_image_le
  rw [Finset.card_range] at up ⊢
  omega

theorem onlyOneExtraPure {K : Candidate} {f : V → OperandId 20} {c} (I : Index K f c EightSquare)
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (sk : (paired f).card=8)
    (all : ∀ d, core K.A K.B d = tagged f d) (d : Bool) (a b : Nat) (ha : a<6) (hb : b<6)
    (ab : a≠b) (az : a≠(if d then 1 else 0)) (bz : b≠(if d then 1 else 0))
    (ap : pure I d a) (bp : pure I d b) : False := by
  classical
  let z : Nat := if d then 1 else 0
  let R : Finset Nat := {z,a,b}
  have ar : a < 6 := ha
  have br : b < 6 := hb
  have zr : z < 6 := by cases d <;> decide
  have za : z ≠ a := Ne.symm az
  have zb : z ≠ b := Ne.symm bz
  have sz : R.card=3 := by simp [R,za,zb,ab]
  have sub : R ⊆ Finset.range 6 := by
    intro i hi
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> exact Finset.mem_range.mpr (by assumption)
  have inj := injectiveUnused I ho sk
  have im : (R.image I.label).card = R.card := Finset.card_image_of_injOn (inj.mono (by exact_mod_cast sub))
  have inc : R.image I.label ⊆ pureSigns K f (shore c d) := by
    intro i hi
    obtain ⟨r,rr,e⟩ : ∃ r ∈ R, I.label r = i := Finset.mem_image.mp hi
    rw [← e]
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at rr
    rcases rr with rfl|rfl|rfl
    · exact I.reserved d
    · exact ap
    · exact bp
  have lim := Restricted.eightPairedPureCap K ho pref all sk (shore c d)
  have card := Finset.card_le_card inc
  omega
end Cached8101.CorePair
#print axioms Cached8101.CorePair.onlyOneExtraPure

