import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FringeRoute
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18NamedShore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Scheme
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h v)
open Scheme18 (weakPay)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1300000
theorem freeThree {K f c i j m} (pair:pureSigns K f c={i,j}) (one:mixed K f c={m}) {s}
    (hs:s∈freeFor K f c):s=i ∨ s=j ∨ s=m:=by
  classical
  by_cases p:s∈pureSigns K f c
  · simp only [pair,Finset.mem_insert,Finset.mem_singleton] at p;tauto
  · have u:s∈mixed K f c:=Finset.mem_sdiff.mpr ⟨hs,p⟩
    exact Or.inr (Or.inr (Finset.mem_singleton.mp (one ▸ u)))

theorem fringeCount {K f} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f) (c):
    (fringe K f c).card=(core K.A K.B c).card-(paired f).card:=by
  unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),taggedCount ho]

theorem physical {K f c i j m} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (one:mixed K f c={m})
    (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    (fringe K f c).card≤weakPay (F.t i) (FreeRoute.g K f c i) (v K f c i)+
      weakPay (F.t j) (FreeRoute.g K f c j) (v K f c j)+v K f c m ∧
    R.n i*v K f c i+R.n j*v K f c j+R.n m*v K f c m≤(actual K f c).x:=by
  classical
  let ok (s:OperandId 20):Prop:=2≤F.t s ∧ 3≤FreeRoute.g K f c s
  let W (s:OperandId 20):Finset V:=if ok s then ∅ else fringeHeld K f c s
  have how (s): (W s).card=weakPay (F.t s) (FreeRoute.g K f c s) (v K f c s):=by
    by_cases good:2≤F.t s ∧ 3≤FreeRoute.g K f c s <;> simp [W,ok,weakPay,good,ProfileRoute.v]
  have sub:fringe K f c⊆(W i∪W j)∪fringeHeld K f c m:=by
    intro p pu
    obtain ⟨s,free,ps,weak⟩:=coveredWeak F ho pref pu
    have bad:¬ok s:=by dsimp only [ok];omega
    have hu:p∈fringeHeld K f c s:=Finset.mem_inter.mpr ⟨pu,ps⟩
    have hw:p∈W s:=by simpa only [W,if_neg bad] using hu
    rcases freeThree pair one free with rfl|rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hw)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hw)
    · exact Finset.mem_union_right _ hu
  have first:=Finset.card_le_card sub
  have mid:=Finset.card_union_le (W i) (W j)
  have last:=Finset.card_union_le (W i∪W j) (fringeHeld K f c m)
  rw [how,how] at mid
  have cost:=R.totalCharges.2
  rw [sumParts K f c,pair,one,Finset.sum_pair ij,Finset.sum_singleton] at cost
  exact ⟨first.trans (last.trans (Nat.add_le_add_right mid _)),(Nat.le_add_right _ _).trans cost⟩

theorem thin {K f c p i} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (pu:p∈fringe K f c) (many:2≤FreeRoute.g K f c i)
    (uniq:∀s∈freeFor K f c,p∈vertices K.A K.B s → s=i): h K f (!c) (f p)≤1:=by
  classical
  by_contra! bad
  obtain ⟨a,am,b,bm,ab⟩:=Finset.one_lt_card.mp (show 1<(tagHeld K f (!c) (f p)).card from bad)
  have line (y) (hy:y∈tagHeld K f (!c) (f p)):FreeRoute.G K f c i⊆near y:=by
    obtain ⟨tag,yh⟩:=Finset.mem_inter.mp hy
    have yc:=mem_sameColor.mp (Finset.mem_filter.mp tag).1
    obtain ⟨s,free,ps,_,pencil⟩:=witness K ho pref pu yh (fun eq=>negFlip c (yc.symm.trans eq))
    rw [←uniq s free ps];exact tagSubset pu pencil
  have sub:FreeRoute.G K f c i⊆near a∩near b:=Finset.subset_inter (line a am) (line b bm)
  exact (Nat.not_le_of_gt many) ((Finset.card_le_card sub).trans (commonSmall _ _ ab))

theorem thinUnlessMixed {K f c p i j m} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (pu:p∈fringe K f c) (pair:pureSigns K f c={i,j}) (one:mixed K f c={m})
    (many:2≤FreeRoute.g K f c i) (empty:v K f c j=0) (outside:p∉fringeHeld K f c m):
    h K f (!c) (f p)≤1:=by
  apply thin ho pref pu many
  intro s free ps
  have hit:p∈fringeHeld K f c s:=Finset.mem_inter.mpr ⟨pu,ps⟩
  rcases freeThree pair one free with eq|rfl|rfl
  · exact eq
  · exact (Finset.notMem_empty p (Finset.card_eq_zero.mp empty ▸ hit)).elim
  · exact (outside hit).elim
end Cached8101.Cross.BlockBudget.Fringe18
