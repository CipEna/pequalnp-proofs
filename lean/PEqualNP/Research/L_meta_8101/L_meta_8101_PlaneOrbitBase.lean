import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchedUniquePure
namespace Cached8101.Plane21
abbrev F := Fin 21
def pen (l : F) : Nat := (#[81939,163878,327756,655512,1311024,524897,1049794,2437,4874,9748,19496,38992,77984,155968,311936,623872,1247744,398337,796674,1593348,1089545] : Array Nat)[l.val]!
def bit (m : Nat) (p : F) := m.testBit p.val
def pts (m : Nat) : Finset F := Finset.univ.filter fun p => bit m p
theorem memPts {m p} : p ∈ pts m ↔ bit m p = true := by simp [pts]
def inc (p l : F) := bit (pen l) p
structure Iso where
  pt : F → F
  ln : F → F
  ip : Function.Injective pt
  il : Function.Injective ln
  keep : ∀ x y, inc (pt x) (ln y) = inc x y
def identity : Iso := ⟨id,id,Function.injective_id,Function.injective_id,fun _ _ => rfl⟩
instance : Inhabited Iso := ⟨identity⟩
def comp (g h : Iso) : Iso := ⟨g.pt ∘ h.pt,g.ln ∘ h.ln,g.ip.comp h.ip,g.il.comp h.il,fun x y => (g.keep _ _).trans (h.keep x y)⟩
def lookup (n : Nat) (p : F) : F := ⟨((n >>> (5*p.val)) % 32) % 21,Nat.mod_lt _ (by decide)⟩
abbrev Valid (p l pi li : Nat) := (∀ x : F, lookup pi (lookup p x)=x) ∧
  (∀ x : F, lookup li (lookup l x)=x) ∧ (∀ x y : F, inc (lookup p x) (lookup l y) = inc x y)
def mkIso (p l pi li : Nat) (v : Valid p l pi li) : Iso :=
  ⟨lookup p,lookup l,Function.LeftInverse.injective v.1,Function.LeftInverse.injective v.2.1,v.2.2⟩
def Moves (A B : Finset F) : Prop := ∃ e : Iso, A.image e.pt = B
theorem growMove {A B C : Finset F} {p} (e : Iso) (m : A.image e.pt=B) (n : Moves (insert (e.pt p) B) C) :
    Moves (insert p A) C := by
  obtain ⟨h,hc⟩ := n
  refine ⟨comp h e,?_⟩
  change Finset.image (h.pt ∘ e.pt) (insert p A) = C
  rw [←Finset.image_image,Finset.image_insert,m,hc]
def NormAt (k : Nat) (L : Array Nat) := ∀ A : Finset F, A.card=k → ∃ r : Fin L.size, Moves A (pts L[r])
theorem emptyNorm : NormAt 0 #[0] := by
  intro A h
  obtain rfl := Finset.card_eq_zero.mp h
  exact ⟨0,identity,by decide⟩
theorem stepNorm {k L M} (prev : NormAt k L)
    (step : ∀ r : Fin L.size, ∀ p : F, p ∉ pts L[r] → ∃ t : Fin M.size, Moves (insert p (pts L[r])) (pts M[t])) :
    NormAt (k+1) M := by
  intro A ha
  obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  have ce := Finset.card_erase_add_one pm
  obtain ⟨r,e,he⟩ := prev (A.erase p) (by omega)
  have absent : e.pt p ∉ pts L[r] := by
    rw [←he]; intro h; obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hx).1 (e.ip eq)
  obtain ⟨t,ht⟩ := step r (e.pt p) absent
  exact ⟨t,by simpa only [Finset.insert_erase pm] using growMove e he ht⟩

theorem checkedMove (e : Iso) {a b : Nat} {p : F}
    (ok : ∀ x : F, bit b (e.pt x) = (decide (x=p) || bit a x)) : Moves (insert p (pts a)) (pts b) := by
  refine ⟨e,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := (Finite.surjective_of_injective e.ip) y
  have mh : e.pt x ∈ Finset.image e.pt (insert p (pts a)) ↔ x ∈ insert p (pts a) := by
    constructor
    · intro mem; obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp mem; exact e.ip eq ▸ hz
    · exact Finset.mem_image_of_mem _
  rw [mh,Finset.mem_insert,memPts,memPts,ok,Bool.or_eq_true,decide_eq_true_eq]
end Cached8101.Plane21
