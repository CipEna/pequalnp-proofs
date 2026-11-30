import PEqualNP.Research.L_meta_8101.L_meta_8101_SignatureClassCapacity
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core paired vertices near protectedTags signature pureSigns
set_option maxHeartbeats 700000 in
theorem threePureBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool) (few : (pureSigns K f c).card≤3) :
    2*(protectedTags f c).card ≤ 13*(pureSigns K f c).card := by
  classical
  let H := protectedTags f c
  let P := pureSigns K f c
  let I := signature K f c
  let C (s) := H.filter fun p => s∈I p
  let E (s) := H.filter fun p => I p={s}
  have subI (p) : I p ⊆ P := by unfold I signature; exact Finset.inter_subset_right
  have cap (s) (sm : s∈P) : (C s).card+(E s).card≤13 := by
    by_cases ex : (E s).Nonempty
    · obtain ⟨p,pm⟩ := ex
      obtain ⟨ph,one⟩ := Finset.mem_filter.mp pm
      have pt : p∈tagged f c := by unfold H protectedTags at ph; exact (Finset.mem_sdiff.mp ph).1
      obtain ⟨m,mc,me,_⟩ := tagPartner ho pt
      have dom := dominantRows K ho pref tight ph mc me (Finset.filter_subset _ _ : C s ⊆ H)
        (fun q qm => (show I p ⊆ I q from one ▸ Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp qm).2))
      change (C s).card+(I p).card≤_ at dom
      rw [one,Finset.card_singleton] at dom
      have d : (near m ∩ C s).card≤5 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (nearFive m)
      have eb := classCapacity K ho pref tight (Finset.filter_subset _ _ : E s ⊆ H)
        (fun q qm => (show I q={s} from (Finset.mem_filter.mp qm).2)) (by simp) (by simp)
      rw [Finset.card_singleton] at eb
      change (E s).card+1≤6 at eb
      change (C s).card+1≤(near m ∩ C s).card+4 at dom
      omega
    · have ez := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ex)
      let R := (P.erase s).powerset.erase ∅
      let F (J : Finset (OperandId 20)) := H.filter fun p => I p=insert s J
      have rs := Finset.card_erase_add_one sm
      have rb : R.card≤3 := by
        have empty : (∅ : Finset (OperandId 20))∈(P.erase s).powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
        have z := Finset.card_erase_add_one empty
        rw [Finset.card_powerset] at z
        change R.card + 1 = _ at z
        change P.card≤3 at few
        have cases : (P.erase s).card=0 ∨ (P.erase s).card=1 ∨ (P.erase s).card=2 := by omega
        rcases cases with a|a|a <;> rw [a] at z <;> omega
      have cv : C s ⊆ R.biUnion F := by
        intro p pm
        obtain ⟨ph,ps⟩ : p∈H ∧ s∈I p := Finset.mem_filter.mp pm
        have sub : (I p).erase s ⊆ P.erase s := by
          intro t tm; obtain ⟨ne,hit⟩ := Finset.mem_erase.mp tm
          exact Finset.mem_erase.mpr ⟨ne,subI p hit⟩
        have n : (I p).erase s ≠ ∅ := by
          intro e
          have one : I p={s} := by rw [←Finset.insert_erase ps,e]; rfl
          exact ex ⟨p,Finset.mem_filter.mpr ⟨ph,one⟩⟩
        rw [Finset.mem_biUnion]
        exact ⟨(I p).erase s,Finset.mem_erase.mpr ⟨n,Finset.mem_powerset.mpr sub⟩,
          Finset.mem_filter.mpr ⟨ph,(Finset.insert_erase ps).symm⟩⟩
      have four (J) (jm : J∈R) : (F J).card≤4 := by
        obtain ⟨ne,ss⟩ := Finset.mem_erase.mp jm
        have sub := Finset.mem_powerset.mp ss
        have absent : s∉J := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
        have nz := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
        have jmax := Finset.card_le_card sub
        change P.card≤3 at few
        have ic := Finset.card_insert_of_notMem absent
        have bound := classCapacity K ho pref tight (Finset.filter_subset _ _ : F J ⊆ H)
          (fun p pm => (show I p=insert s J from (Finset.mem_filter.mp pm).2)) (by omega) (by omega)
        change (F J).card + (insert s J).card ≤ 6 at bound
        omega
      have cover : (C s).card ≤ R.card*4 := (Finset.card_le_card cv).trans (Finset.card_biUnion_le_card_mul R F 4 four)
      omega
  have pos (p) (ph : p∈H) := (sigBudget K ho pref ph).1
  have row (p) (ph : p∈H) : 2≤(P.filter fun s => s∈I p).card+(P.filter fun s => I p={s}).card := by
    have eq : (P.filter fun s => s∈I p)=I p := Finset.ext (fun x => ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨subI p h,h⟩⟩)
    rw [eq]
    by_cases small : (I p).card=1
    · obtain ⟨s,one⟩ := Finset.card_eq_one.mp small
      have ps : s∈I p := one ▸ Finset.mem_singleton_self s
      have oneMore := Finset.card_pos.mpr (show (P.filter fun s => I p={s}).Nonempty from ⟨s,Finset.mem_filter.mpr ⟨subI p ps,one⟩⟩)
      omega
    · have imp : 1≤(I p).card := pos p ph; omega
  have rows := Finset.sum_le_sum (s := H) row
  have cols := Finset.sum_le_sum (s := P) cap
  simp only [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at rows cols
  have d1 : (∑ p∈H, (P.filter fun s => s∈I p).card) = ∑ s∈P, (C s).card := by
    simp only [C,Finset.card_filter]; exact Finset.sum_comm
  have d2 : (∑ p∈H, (P.filter fun s => I p={s}).card) = ∑ s∈P, (E s).card := by
    simp only [E,Finset.card_filter]; exact Finset.sum_comm
  rw [d1,d2] at rows
  change 2*H.card ≤ 13*P.card
  omega

theorem densePurity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool) :
    (20≤(paired f).card → 3≤(pureSigns K f c).card) ∧ (21≤(paired f).card → 4≤(pureSigns K f c).card) := by
  have low := protectedCount K ho c
  constructor <;> intro many <;> by_contra! few <;> have := threePureBudget K ho pref tight c (by omega) <;> omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.densePurity
