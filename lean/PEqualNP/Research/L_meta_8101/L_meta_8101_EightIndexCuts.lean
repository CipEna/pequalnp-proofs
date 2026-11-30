import PEqualNP.Research.L_meta_8101.L_meta_8101_EightWindowIndex
namespace Cached8101.Restricted.EightCuts
variable {c : Bool} {m : EightWindow c} (I : EightIndex m)
abbrev edge (p : Fin 8) (w : Fin 4) := I.x p ∈ near (I.w w).val
abbrev own (p q : Fin 8) := I.x q ∈ near (m.target (I.x p))
abbrev back (p : Fin 8) (w : Fin 4) := (I.w w).val ∈ m.B (I.x p)
abbrev route (p : Fin 8) (w : Fin 4) := I.r p = w

theorem cardThrough (S : Finset (Fin 8)) {v} (all : ∀ p ∈ S, I.x p ∈ near v) : S.card ≤ (near v ∩ m.D).card := by
  have sub : S.image I.x ⊆ near v ∩ m.D := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_inter.mpr ⟨all p hp,I.inside p⟩
  rw [← Finset.card_image_of_injective S I.inj]
  exact Finset.card_le_card sub

theorem fourThrough (S : Finset (Fin 8)) {v} (all : ∀ p ∈ S, I.x p ∈ near v) : S.card ≤ 4 :=
  (cardThrough I S all).trans (m.cap v)

theorem threeTagged (S : Finset (Fin 8)) (t : Fin 8) (tt : t.val < 4)
    (all : ∀ p ∈ S, own I t p) : S.card ≤ 3 := by
  have b := cardThrough I S all
  have lim := m.cap (m.target (I.x t))
  by_contra! high
  exact m.separate _ (I.tag t tt) (m.four _ (by omega))

theorem threeRouted (S : Finset (Fin 8)) (w : Fin 4) (all : ∀ p ∈ S, route I p w) : S.card ≤ 3 := by
  classical
  have sub : S.image I.x ⊆ m.D.filter (fun v => m.route v = (I.w w).val) := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨I.inside p,(I.right p).symm.trans (congrArg (fun j => (I.w j).val) (all p hp))⟩
  rw [← Finset.card_image_of_injective S I.inj]
  exact (Finset.card_le_card sub).trans (m.supply _)

theorem twoBack (S : Finset (Fin 4)) (p : Fin 8) (all : ∀ j ∈ S, back I p j) : S.card ≤ 2 := by
  have sub : S.image (fun j => (I.w j).val) ⊆ m.B (I.x p) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact all j hj
  rw [← Finset.card_image_of_injective S (show Function.Injective (fun j => (I.w j).val) from fun _ _ e => I.w.injective (Subtype.ext e))]
  exact (Finset.card_le_card sub).trans (m.two _ (I.inside p))

abbrev thin (p : Fin 8) := (m.B (I.x p)).card ≤ 1

theorem thinOfOnly (p : Fin 8) (w : Fin 4) (out : ∀ j, j ≠ w → ¬ back I p j) : thin I p := by
  have sub : m.B (I.x p) ⊆ {(I.w w).val} := by
    intro z zp
    let j := I.w.symm ⟨z,m.subset _ (I.inside p) zp⟩
    have eq : (I.w j).val = z := congrArg Subtype.val (I.w.apply_symm_apply _)
    have jw : j = w := by
      by_contra diff
      exact out j diff (by unfold back; rw [eq]; exact zp)
    exact Finset.mem_singleton.mpr (eq.symm.trans (congrArg (fun i => (I.w i).val) jw))
  exact by simpa only [Finset.card_singleton] using Finset.card_le_card sub

theorem oneThin (S : Finset (Fin 8)) (all : ∀ p ∈ S, thin I p) : S.card ≤ 1 := by
  have sub : S.image I.x ⊆ m.D.filter (fun x => (m.B x).card ≤ 1) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨I.inside p,all p hp⟩
  rw [← Finset.card_image_of_injective S I.inj]
  exact (Finset.card_le_card sub).trans m.thin

theorem omittedOne (p q : Fin 8) (w : Fin 4) (pq : p ≠ q) (out : ∀ j, j ≠ w → ¬ back I p j)
    (no : ¬own I p q) : edge I q w ∧ ¬back I q w := by
  obtain ⟨z,zp,zq,inc⟩ := (m.omission _ (I.inside p) _ (I.inside q) (I.inj.ne pq)).resolve_left no
  let j := I.w.symm ⟨z,m.subset _ (I.inside p) zp⟩
  have eq : (I.w j).val = z := congrArg Subtype.val (I.w.apply_symm_apply _)
  have jw : j = w := by
    by_contra diff
    exact out j diff (by unfold back; rw [eq]; exact zp)
  rw [←jw]
  unfold edge back
  rw [eq]
  exact ⟨inc,zq⟩

theorem localEdge (p q : Fin 8) (w : Fin 4) (pq : p ≠ q) (r : route I p w) (inside : back I q w) : own I p q := by
  apply m.localize _ (I.inside p) _ (I.inside q) (I.inj.ne pq)
  rw [← I.right p,r]
  exact inside

theorem omitted (p q : Fin 8) (r s : Fin 4) (pq : p ≠ q) (rs : r ≠ s) (bp : back I p r) (bs : back I p s)
    (no : ¬own I p q) : (edge I q r ∧ ¬back I q r) ∨ (edge I q s ∧ ¬back I q s) := by
  obtain ⟨z,zp,zq,inc⟩ := (m.omission _ (I.inside p) _ (I.inside q) (I.inj.ne pq)).resolve_left no
  let z' := I.w.symm ⟨z,m.subset _ (I.inside p) zp⟩
  have wz : (I.w z').val = z := congrArg Subtype.val (I.w.apply_symm_apply _)
  have ez := (I.pair p z').mp (wz ▸ zp)
  have er := (I.pair p r).mp bp
  have es := (I.pair p s).mp bs
  have sel : z' = r ∨ z' = s := by grind
  have hit : edge I q z' ∧ ¬back I q z' := by
    unfold edge back
    rw [wz]
    exact ⟨inc,zq⟩
  exact sel.elim (fun e => .inl (e ▸ hit)) (fun e => .inr (e ▸ hit))

theorem common (p q : Fin 8) (pq : p ≠ q) {y z : V} (diff : y ≠ z)
    (a : I.x p ∈ near y) (b : I.x p ∈ near z) (u : I.x q ∈ near y) (v : I.x q ∈ near z) : False :=
  (I.inj.ne pq) (Finset.card_le_one.mp (commonSmall y z diff) _ (Finset.mem_inter.mpr ⟨a,b⟩) _ (Finset.mem_inter.mpr ⟨u,v⟩))

theorem lineDiff (a b : Fin 4) (ab : a ≠ b) : (I.w a).val ≠ (I.w b).val := fun e => ab (I.w.injective (Subtype.ext e))
theorem mixedDiff (a : Fin 4) (b : Fin 8) (tag : b.val < 4) : (I.w a).val ≠ m.target (I.x b) := fun e =>
  m.separate _ (I.tag b tag) (e ▸ (I.w a).property)
theorem tagDiff (a b : Fin 8) (atg : a.val < 4) (btg : b.val < 4) (ab : a ≠ b) :
    m.target (I.x a) ≠ m.target (I.x b) := fun e => I.inj.ne ab (m.unique (I.tag a atg) (I.tag b btg) e)

theorem routeSorted (p q : Fin 8) (adj : p.val+1=q.val) (lo : p.val ≠ 0) (hi : p.val ≠ 3) : (I.r p).val ≤ (I.r q).val := by
  have h := I.sorted p q adj lo hi
  omega

theorem spareSorted (p q : Fin 8) (adj : p.val+1=q.val) (lo : p.val ≠ 0) (hi : p.val ≠ 3)
    (r : I.r p = I.r q) : (I.b p).val ≤ (I.b q).val := by
  have h := I.sorted p q adj lo hi
  rw [r] at h
  omega
end Cached8101.Restricted.EightCuts
#print axioms Cached8101.Restricted.EightCuts.omitted
