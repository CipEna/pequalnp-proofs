import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairTarget
import PEqualNP.Research.L_meta_8101.L_meta_8101_FourPoolGlobal
namespace Cached8101.CorePair
open SixCore (core)
attribute [local irreducible] core paired tagged pureSigns unusedSigns
abbrev SevenSquare : Shape := ⟨7,1,1⟩
theorem injectiveSevenUnused {K : Candidate} {f : V → OperandId 20} {c} (I : Index K f c SevenSquare)
    (ho : ∀ v, Owns K.A K.B v (f v)) (sk : (paired f).card=7) :
    Set.InjOn I.label (Finset.range 5 : Finset Nat) := by
  classical
  have all : unusedSigns f ⊆ (Finset.range 5).image I.label := by
    intro s su
    obtain ⟨r,hr,e⟩ := I.unused s su
    exact Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,e⟩
  have low := Finset.card_le_card all
  have count : (unusedSigns f).card+2=(paired f).card := by simpa only [unusedSigns] using sharedUnusedCount ho
  apply Finset.injOn_of_card_image_eq
  have up : ((Finset.range 5).image I.label).card ≤ (Finset.range 5).card := Finset.card_image_le
  rw [Finset.card_range] at up ⊢
  omega

theorem onlyOneExtraSevenPure {K : Candidate} {f : V → OperandId 20} {c} (I : Index K f c SevenSquare)
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (sk : (paired f).card=7)
    (coresz : ∀ d, (core K.A K.B d).card=8) (d : Bool) (a b : Nat) (ha : a<5) (hb : b<5)
    (ab : a≠b) (az : a≠(if d then 1 else 0)) (bz : b≠(if d then 1 else 0))
    (ap : pure I d a) (bp : pure I d b) : False := by
  classical
  let z : Nat := if d then 1 else 0
  let R : Finset Nat := {z,a,b}
  have ar : a < 5 := ha
  have br : b < 5 := hb
  have zr : z < 5 := by cases d <;> decide
  have za : z ≠ a := Ne.symm az
  have zb : z ≠ b := Ne.symm bz
  have sz : R.card=3 := by simp [R,za,zb,ab]
  have sub : R ⊆ Finset.range 5 := by
    intro i hi
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> exact Finset.mem_range.mpr (by assumption)
  have inj := injectiveSevenUnused I ho sk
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
  have lim := Restricted.poolPurityBound K ho pref (show 6 ≤ (paired f).card by omega) (shore c d) (le_of_eq (coresz _).symm)
  rw [coresz] at lim
  have card := Finset.card_le_card inc
  omega
end Cached8101.CorePair
#print axioms Cached8101.CorePair.onlyOneExtraSevenPure
