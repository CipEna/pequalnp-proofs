import PEqualNP.Research.L_meta_8101.L_meta_8101_EightIndexCuts
import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8TraceInput
namespace Cached8101.OS8Trace
open Restricted Restricted.EightCuts
set_option maxRecDepth 8000
def value {c} {m : EightWindow c} (I : EightIndex m) (i : Nat) : Prop := match i with
  | 1 => back I 0 0
  | 2 => back I 0 1
  | 3 => back I 0 2
  | 4 => back I 0 3
  | 5 => route I 0 0
  | 6 => route I 0 1
  | 7 => route I 0 2
  | 8 => route I 0 3
  | 9 => own I 0 0
  | 10 => own I 0 1
  | 11 => own I 0 2
  | 12 => own I 0 3
  | 13 => own I 0 4
  | 14 => own I 0 5
  | 15 => own I 0 6
  | 16 => own I 0 7
  | 17 => thin I 0
  | 18 => back I 1 0
  | 19 => back I 1 1
  | 20 => back I 1 2
  | 21 => back I 1 3
  | 22 => edge I 1 0
  | 23 => edge I 1 1
  | 24 => edge I 1 2
  | 25 => edge I 1 3
  | 26 => back I 2 0
  | 27 => back I 2 1
  | 28 => back I 2 2
  | 29 => back I 2 3
  | 30 => edge I 2 0
  | 31 => edge I 2 1
  | 32 => edge I 2 2
  | 33 => edge I 2 3
  | 34 => back I 3 0
  | 35 => back I 3 1
  | 36 => back I 3 2
  | 37 => back I 3 3
  | 38 => edge I 3 0
  | 39 => edge I 3 1
  | 40 => edge I 3 2
  | 41 => edge I 3 3
  | 42 => back I 4 0
  | 43 => back I 4 1
  | 44 => back I 4 2
  | 45 => back I 4 3
  | 46 => edge I 4 0
  | 47 => edge I 4 1
  | 48 => edge I 4 2
  | 49 => edge I 4 3
  | 50 => back I 5 0
  | 51 => back I 5 1
  | 52 => back I 5 2
  | 53 => back I 5 3
  | 54 => edge I 5 0
  | 55 => edge I 5 1
  | 56 => edge I 5 2
  | 57 => edge I 5 3
  | 58 => back I 6 0
  | 59 => back I 6 1
  | 60 => back I 6 2
  | 61 => back I 6 3
  | 62 => edge I 6 0
  | 63 => edge I 6 1
  | 64 => edge I 6 2
  | 65 => edge I 6 3
  | 66 => back I 7 0
  | 67 => back I 7 1
  | 68 => back I 7 2
  | 69 => back I 7 3
  | 70 => edge I 7 0
  | 71 => edge I 7 1
  | 72 => edge I 7 2
  | 73 => edge I 7 3
  | 74 => route I 1 0
  | 75 => route I 1 1
  | 76 => route I 1 2
  | 77 => route I 1 3
  | 78 => own I 1 0
  | 79 => own I 1 1
  | 80 => own I 1 2
  | 81 => own I 1 3
  | 82 => own I 1 4
  | 83 => own I 1 5
  | 84 => own I 1 6
  | 85 => own I 1 7
  | 86 => thin I 1
  | 87 => edge I 0 0
  | 88 => edge I 0 1
  | 89 => edge I 0 2
  | 90 => edge I 0 3
  | 91 => route I 2 0
  | 92 => route I 2 1
  | 93 => route I 2 2
  | 94 => route I 2 3
  | 95 => own I 2 0
  | 96 => own I 2 1
  | 97 => own I 2 2
  | 98 => own I 2 3
  | 99 => own I 2 4
  | 100 => own I 2 5
  | 101 => own I 2 6
  | 102 => own I 2 7
  | 103 => thin I 2
  | 104 => route I 3 0
  | 105 => route I 3 1
  | 106 => route I 3 2
  | 107 => route I 3 3
  | 108 => own I 3 0
  | 109 => own I 3 1
  | 110 => own I 3 2
  | 111 => own I 3 3
  | 112 => own I 3 4
  | 113 => own I 3 5
  | 114 => own I 3 6
  | 115 => own I 3 7
  | 116 => thin I 3
  | 117 => route I 4 0
  | 118 => route I 4 1
  | 119 => route I 4 2
  | 120 => route I 4 3
  | 121 => own I 4 0
  | 122 => own I 4 1
  | 123 => own I 4 2
  | 124 => own I 4 3
  | 125 => own I 4 4
  | 126 => own I 4 5
  | 127 => own I 4 6
  | 128 => own I 4 7
  | 129 => thin I 4
  | 130 => route I 5 0
  | 131 => route I 5 1
  | 132 => route I 5 2
  | 133 => route I 5 3
  | 134 => own I 5 0
  | 135 => own I 5 1
  | 136 => own I 5 2
  | 137 => own I 5 3
  | 138 => own I 5 4
  | 139 => own I 5 5
  | 140 => own I 5 6
  | 141 => own I 5 7
  | 142 => thin I 5
  | 143 => route I 6 0
  | 144 => route I 6 1
  | 145 => route I 6 2
  | 146 => route I 6 3
  | 147 => own I 6 0
  | 148 => own I 6 1
  | 149 => own I 6 2
  | 150 => own I 6 3
  | 151 => own I 6 4
  | 152 => own I 6 5
  | 153 => own I 6 6
  | 154 => own I 6 7
  | 155 => thin I 6
  | 156 => route I 7 0
  | 157 => route I 7 1
  | 158 => route I 7 2
  | 159 => route I 7 3
  | 160 => own I 7 0
  | 161 => own I 7 1
  | 162 => own I 7 2
  | 163 => own I 7 3
  | 164 => own I 7 4
  | 165 => own I 7 5
  | 166 => own I 7 6
  | 167 => own I 7 7
  | 168 => thin I 7
  | 169 => (I.w 0).val = (m.target (I.x 4))
  | 170 => (I.w 0).val = (m.target (I.x 5))
  | 171 => (I.w 0).val = (m.target (I.x 6))
  | 172 => (I.w 0).val = (m.target (I.x 7))
  | 173 => (I.w 1).val = (m.target (I.x 4))
  | 174 => (I.w 1).val = (m.target (I.x 5))
  | 175 => (I.w 1).val = (m.target (I.x 6))
  | 176 => (I.w 1).val = (m.target (I.x 7))
  | 177 => (I.w 2).val = (m.target (I.x 4))
  | 178 => (I.w 2).val = (m.target (I.x 5))
  | 179 => (I.w 2).val = (m.target (I.x 6))
  | 180 => (I.w 2).val = (m.target (I.x 7))
  | 181 => (I.w 3).val = (m.target (I.x 4))
  | 182 => (I.w 3).val = (m.target (I.x 5))
  | 183 => (I.w 3).val = (m.target (I.x 6))
  | 184 => (I.w 3).val = (m.target (I.x 7))
  | 185 => (m.target (I.x 0)) = (m.target (I.x 4))
  | 186 => (m.target (I.x 0)) = (m.target (I.x 5))
  | 187 => (m.target (I.x 0)) = (m.target (I.x 6))
  | 188 => (m.target (I.x 0)) = (m.target (I.x 7))
  | 189 => (m.target (I.x 1)) = (m.target (I.x 4))
  | 190 => (m.target (I.x 1)) = (m.target (I.x 5))
  | 191 => (m.target (I.x 1)) = (m.target (I.x 6))
  | 192 => (m.target (I.x 1)) = (m.target (I.x 7))
  | 193 => (m.target (I.x 2)) = (m.target (I.x 4))
  | 194 => (m.target (I.x 2)) = (m.target (I.x 5))
  | 195 => (m.target (I.x 2)) = (m.target (I.x 6))
  | 196 => (m.target (I.x 2)) = (m.target (I.x 7))
  | 197 => (m.target (I.x 3)) = (m.target (I.x 4))
  | 198 => (m.target (I.x 3)) = (m.target (I.x 5))
  | 199 => (m.target (I.x 3)) = (m.target (I.x 6))
  | 200 => (m.target (I.x 3)) = (m.target (I.x 7))
  | 201 => (m.target (I.x 4)) = (m.target (I.x 5))
  | 202 => (m.target (I.x 4)) = (m.target (I.x 6))
  | 203 => (m.target (I.x 4)) = (m.target (I.x 7))
  | 204 => (m.target (I.x 5)) = (m.target (I.x 6))
  | 205 => (m.target (I.x 5)) = (m.target (I.x 7))
  | 206 => (m.target (I.x 6)) = (m.target (I.x 7))
  | _ => False
theorem cutP {P0 : Prop} (bad : ¬ P0 → False) : P0 := by
  classical
  exact if a0 : ¬ P0 then (False.elim (bad a0)) else (let z := a0; (Classical.byContradiction (fun n => z n)))

theorem cutPPPP {P0 P1 P2 P3 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → False) : P0 ∨ P1 ∨ P2 ∨ P3 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPP {P0 P1 P2 P3 P4 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPN {P0 P1 P2 P3 P4 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → P4 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ ¬ P4 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr z)))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPNNNN {P0 P1 P2 P3 P4 : Prop} (bad : ¬ P0 → P1 → P2 → P3 → P4 → False) : P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr z)))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNPN {P0 P1 P2 : Prop} (bad : P0 → ¬ P1 → P2 → False) : ¬ P0 ∨ P1 ∨ ¬ P2 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (if a2 : P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr z)))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNP {P0 P1 P2 : Prop} (bad : P0 → P1 → ¬ P2 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPP {P0 P1 P2 P3 P4 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → ¬ P4 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ P4 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPN {P0 P1 P2 P3 P4 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → P4 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ ¬ P4 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr z)))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPNP {P0 P1 P2 P3 P4 : Prop} (bad : P0 → P1 → ¬ P2 → P3 → ¬ P4 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ ¬ P3 ∨ P4 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : P3 then (if a4 : ¬ P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPNN {P0 P1 P2 P3 P4 : Prop} (bad : P0 → P1 → ¬ P2 → P3 → P4 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ ¬ P3 ∨ ¬ P4 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : P3 then (if a4 : P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr z)))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNN {P0 P1 P2 : Prop} (bad : P0 → P1 → P2 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr z)))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNN {P0 P1 P2 P3 P4 : Prop} (bad : P0 → P1 → P2 → P3 → P4 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr z)))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))
theorem collect2 {n : Nat} {P : Fin n → Prop} (i0 i1 : Fin n) (h0 : P i0) (h1 : P i1) : ∀ x ∈ ({i0,i1} : Finset (Fin n)), P x := by
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact h0
  · exact h1

theorem collect3 {n : Nat} {P : Fin n → Prop} (i0 i1 i2 : Fin n) (h0 : P i0) (h1 : P i1) (h2 : P i2) : ∀ x ∈ ({i0,i1,i2} : Finset (Fin n)), P x := by
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

theorem collect4 {n : Nat} {P : Fin n → Prop} (i0 i1 i2 i3 : Fin n) (h0 : P i0) (h1 : P i1) (h2 : P i2) (h3 : P i3) : ∀ x ∈ ({i0,i1,i2,i3} : Finset (Fin n)), P x := by
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem collect5 {n : Nat} {P : Fin n → Prop} (i0 i1 i2 i3 i4 : Fin n) (h0 : P i0) (h1 : P i1) (h2 : P i2) (h3 : P i3) (h4 : P i4) : ∀ x ∈ ({i0,i1,i2,i3,i4} : Finset (Fin n)), P x := by
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end Cached8101.OS8Trace
