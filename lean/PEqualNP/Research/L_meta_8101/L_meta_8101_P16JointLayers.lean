import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareLayers
namespace Cached8101.Cross.BlockBudget.Bare16
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1000000
theorem jointFloor {K f S c k a b p q m D} (C:State K f S c k a b p q m D)
    (lim:m≤1) (col:∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤3)
    (row:∀x∈core K.A K.B c,degree (core K.A K.B (!c)) x≤3)
    {v} (one:run k (b-k) D.flip m 4 v q k D.z D.y (k-D.x) (b-k-D.w) 0=true)
    (two:run k (a-k) D m 1 0 p k D.z D.x (k-D.y) (a-k-D.w) 0=true):k+v≤D.z+D.y:=by
  classical
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c
  obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨L⟩:=getProfile K C.owns C.prefers (!c)
  obtain ⟨G⟩:=blockedFreeRoute K C.owns C.prefers L
  have cap:=secondLayer F C.owns C.prefers (actualBack C R F lim col row two)
  rw [C.shared,C.allocation] at cap
  have lower:=actualBack C.flip L G lim (by simpa only [Bool.not_not] using row) (by simpa only [Bool.not_not] using col) one
  change v≤_ at lower
  have pop:=lower.trans (firstLayer G C.owns C.prefers)
  simp only [Bool.not_not] at pop
  have depthBound:=threeDepths (tagged f (!c)) (tagged f c)
  rw [symmetric (tagged f (!c)) (tagged f c)] at depthBound
  change _≤(actual K f c).z at depthBound
  rw [C.allocation] at depthBound
  omega
theorem emptyRows {K f S c k a b p q m D} (C:State K f S c k a b p q m D)
    (lim:m≤1) (col:∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤3)
    (row:∀x∈core K.A K.B c,degree (core K.A K.B (!c)) x≤3)
    (chk:run k (a-k) D m 0 0 p k D.z D.x (k-D.y) (a-k-D.w) 0=true):False:=by
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c;obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  exact actualBack C R F lim col row chk
end Cached8101.Cross.BlockBudget.Bare16
#print axioms Cached8101.Cross.BlockBudget.Bare16.jointFloor
