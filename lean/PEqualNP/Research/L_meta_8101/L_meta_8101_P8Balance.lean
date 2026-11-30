import PEqualNP.Defs
namespace Cached8101.LabelBalance
variable {α β : Type} [DecidableEq α] [DecidableEq β]
def fiber (A : Finset α) (s : α→β) (j : β) := A.filter fun p => s p=j
theorem total {A : Finset α} {s : α→β} {J : Finset β} (maps : ∀p∈A,s p∈J) :
    ∑j∈J,(fiber A s j).card=A.card := by
  have m : (A : Set α).MapsTo s ↑J:=maps
  simpa [fiber] using Finset.sum_fiberwise_of_maps_to m (fun _ => (1:Nat))
theorem cap {A : Finset α} {s : α→β} {J : Finset β} (maps : ∀p∈A,s p∈J)
    (bound : ∀j∈J,(fiber A s j).card≤2) : A.card≤2*J.card := by
  have v:=Finset.sum_le_sum bound
  rw [total maps,Finset.sum_const,smul_eq_mul] at v; omega

/-- Two equally large sets share a universe of at most ten elements.
Any label used in both sets has at most two carriers in either.
The exclusion of each individual carrier tightens equality at eight. -/
theorem rigid {T H : Finset α} {J : Finset β} (s : α→β) {k : Nat}
    (tk : T.card=k) (hk : H.card=k) (size : (T∪H).card≤10)
    (budget : J.card+4≤k) (eight : k≤8)
    (tm : ∀p∈T,s p∈J) (hm : ∀q∈H,s q∈J)
    (left : ∀p∈T,((fiber H s (s p)).erase p).card≤1)
    (right : ∀q∈H,((fiber T s (s q)).erase q).card≤1) :
    k=8 ∧ J.card=4 ∧ T=H := by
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
  have tsub : T⊆H := by
    intro p pt
    by_contra ph
    have jp : s p∈A:=Finset.mem_image_of_mem _ pt
    have hmap (x) (xm : x∈H) : s x∈A:=equal ▸ Finset.mem_image_of_mem _ xm
    have all:=total hmap
    have z:=left p pt
    have pn : p∉fiber H s (s p):=fun mem => ph (Finset.mem_filter.mp mem).1
    rw [Finset.erase_eq_of_notMem pn] at z
    have split:=Finset.add_sum_erase A (fun j => (fiber H s j).card) jp
    have less:=Finset.sum_le_sum (s:=A.erase (s p)) (fun j jm => lcap (Finset.mem_erase.mp jm).2)
    rw [Finset.sum_const,smul_eq_mul] at less
    have c:=Finset.card_erase_add_one jp
    omega
  exact ⟨info.1,info.2.1,Finset.eq_of_subset_of_card_le tsub (by omega)⟩
end Cached8101.LabelBalance
#print axioms Cached8101.LabelBalance.rigid
