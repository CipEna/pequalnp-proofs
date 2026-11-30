import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Balance
namespace Cached8101.LabelBalance
variable {α β : Type} [DecidableEq α] [DecidableEq β]
theorem nearRigid {T H : Finset α} {J : Finset β} (s : α→β) {k : Nat}
    (tk : T.card=k) (hk : k≤H.card+1) (size : (T∪H).card≤9)
    (budget : J.card+4≤k) (eight : k≤8)
    (tm : ∀p∈T,s p∈J) (hm : ∀q∈H,s q∈J)
    (left : ∀p∈T,((fiber H s (s p)).erase p).card≤1)
    (right : ∀q∈H,((fiber T s (s q)).erase q).card≤1) :
    k=8 ∧ J.card=4 ∧ H⊆T := by
  classical
  have plus {F : Finset α} {p : α} (h : (F.erase p).card≤1) : F.card≤2 := by
    by_cases pm : p∈F
    · have z:=Finset.card_erase_add_one pm; omega
    · rw [Finset.erase_eq_of_notMem pm] at h; omega
  let A:=T.image s
  let B:=H.image s
  have aj : A⊆J := Finset.image_subset_iff.mpr tm
  have bj : B⊆J := Finset.image_subset_iff.mpr hm
  have lcap {j} (jm : j∈A) : (fiber H s j).card≤2 := by
    obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp jm
    exact plus (left p pm)
  have rcap {j} (jm : j∈B) : (fiber T s j).card≤2 := by
    obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp jm
    exact plus (right q qm)
  have overlap := Finset.card_union_add_card_inter T H
  have common : (T∩H).card≤2*(A∩B).card := by
    apply cap (s:=s)
    · intro p pm
      obtain ⟨pt,ph⟩:=Finset.mem_inter.mp pm
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ pt,Finset.mem_image_of_mem _ ph⟩
    · intro j jm
      have sub : fiber (T∩H) s j⊆fiber T s j := Finset.filter_subset_filter _ Finset.inter_subset_left
      exact (Finset.card_le_card sub).trans (rcap (Finset.mem_inter.mp jm).2)
  have forward (ab : A⊆B) : A=B := by
    have bound := cap (s:=s) (J:=A) (fun p (pm : p∈T) => Finset.mem_image_of_mem s pm) (fun _ h => rcap (ab h))
    have n := Finset.card_le_card bj
    by_contra ne
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ab,ne⟩)
    omega
  have reverse (ba : B⊆A) : A=B := by
    have bound := cap (s:=s) (J:=B) (fun q (qm : q∈H) => Finset.mem_image_of_mem s qm) (fun _ h => lcap (ba h))
    have n := Finset.card_le_card aj
    by_contra ne
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ba,Ne.symm ne⟩)
    omega
  have equal : A=B := by
    by_contra neq
    obtain ⟨p,pa,pb⟩:=Finset.not_subset.mp (fun h => neq (forward h))
    obtain ⟨q,qb,qa⟩:=Finset.not_subset.mp (fun h => neq (reverse h))
    have pq : p≠q:=fun e => pb (e ▸ qb)
    have room : A∩B⊆(J.erase p).erase q := by
      intro j jm
      obtain ⟨ja,jb⟩:=Finset.mem_inter.mp jm
      exact Finset.mem_erase.mpr ⟨fun e => qa (e ▸ ja),Finset.mem_erase.mpr ⟨fun e => pb (e ▸ jb),aj ja⟩⟩
    have limit:=Finset.card_le_card room
    have cp:=Finset.card_erase_add_one (aj pa)
    have cq:=Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨pq.symm,bj qb⟩ : q∈J.erase p)
    omega
  have tf: T.card≤2*A.card:=cap (s:=s) (fun p (pm : p∈T) => Finset.mem_image_of_mem _ pm)
    (fun _ jm => rcap (equal ▸ jm))
  have ac:=Finset.card_le_card aj
  have info : k=8 ∧ J.card=4 ∧ A.card=4 := by omega
  have hsub : H⊆T := by
    intro q qh
    by_contra qt
    have jq : s q∈A:=equal ▸ Finset.mem_image_of_mem _ qh
    have tmap (x) (xm : x∈T) : s x∈A:=Finset.mem_image_of_mem _ xm
    have all:=total tmap
    have z:=right q qh
    have qn : q∉fiber T s (s q):=fun mem => qt (Finset.mem_filter.mp mem).1
    rw [Finset.erase_eq_of_notMem qn] at z
    have split:=Finset.add_sum_erase A (fun j => (fiber T s j).card) jq
    have less:=Finset.sum_le_sum (s:=A.erase (s q)) (fun j jm => rcap (equal ▸ (Finset.mem_erase.mp jm).2))
    rw [Finset.sum_const,smul_eq_mul] at less
    have card:=Finset.card_erase_add_one jq
    omega
  exact ⟨info.1,info.2.1,hsub⟩
end Cached8101.LabelBalance
#print axioms Cached8101.LabelBalance.nearRigid
