import PEqualNP.Research.L_meta_8101.L_meta_8101_NineIndexCuts
import PEqualNP.Research.L_meta_8101.L_meta_8101_NO9TraceInput
namespace Cached8101.NO9Trace
open Restricted Restricted.NineCuts
set_option maxRecDepth 8000
def value {c} {m : NineWindow c} (I : NineIndex m) (i : Nat) : Prop := match i with
  | 1 => back I 0 0
  | 2 => back I 0 1
  | 3 => back I 0 2
  | 4 => back I 0 3
  | 5 => back I 0 4
  | 6 => route I 0 0
  | 7 => route I 0 1
  | 8 => route I 0 2
  | 9 => route I 0 3
  | 10 => route I 0 4
  | 11 => own I 0 0
  | 12 => own I 0 1
  | 13 => own I 0 2
  | 14 => own I 0 3
  | 15 => own I 0 4
  | 16 => own I 0 5
  | 17 => own I 0 6
  | 18 => own I 0 7
  | 19 => own I 0 8
  | 20 => back I 1 0
  | 21 => back I 1 1
  | 22 => back I 1 2
  | 23 => back I 1 3
  | 24 => back I 1 4
  | 25 => edge I 1 0
  | 26 => edge I 1 1
  | 27 => edge I 1 2
  | 28 => edge I 1 3
  | 29 => edge I 1 4
  | 30 => back I 2 0
  | 31 => back I 2 1
  | 32 => back I 2 2
  | 33 => back I 2 3
  | 34 => back I 2 4
  | 35 => edge I 2 0
  | 36 => edge I 2 1
  | 37 => edge I 2 2
  | 38 => edge I 2 3
  | 39 => edge I 2 4
  | 40 => back I 3 0
  | 41 => back I 3 1
  | 42 => back I 3 2
  | 43 => back I 3 3
  | 44 => back I 3 4
  | 45 => edge I 3 0
  | 46 => edge I 3 1
  | 47 => edge I 3 2
  | 48 => edge I 3 3
  | 49 => edge I 3 4
  | 50 => back I 4 0
  | 51 => back I 4 1
  | 52 => back I 4 2
  | 53 => back I 4 3
  | 54 => back I 4 4
  | 55 => edge I 4 0
  | 56 => edge I 4 1
  | 57 => edge I 4 2
  | 58 => edge I 4 3
  | 59 => edge I 4 4
  | 60 => back I 5 0
  | 61 => back I 5 1
  | 62 => back I 5 2
  | 63 => back I 5 3
  | 64 => back I 5 4
  | 65 => edge I 5 0
  | 66 => edge I 5 1
  | 67 => edge I 5 2
  | 68 => edge I 5 3
  | 69 => edge I 5 4
  | 70 => back I 6 0
  | 71 => back I 6 1
  | 72 => back I 6 2
  | 73 => back I 6 3
  | 74 => back I 6 4
  | 75 => edge I 6 0
  | 76 => edge I 6 1
  | 77 => edge I 6 2
  | 78 => edge I 6 3
  | 79 => edge I 6 4
  | 80 => back I 7 0
  | 81 => back I 7 1
  | 82 => back I 7 2
  | 83 => back I 7 3
  | 84 => back I 7 4
  | 85 => edge I 7 0
  | 86 => edge I 7 1
  | 87 => edge I 7 2
  | 88 => edge I 7 3
  | 89 => edge I 7 4
  | 90 => back I 8 0
  | 91 => back I 8 1
  | 92 => back I 8 2
  | 93 => back I 8 3
  | 94 => back I 8 4
  | 95 => edge I 8 0
  | 96 => edge I 8 1
  | 97 => edge I 8 2
  | 98 => edge I 8 3
  | 99 => edge I 8 4
  | 100 => route I 1 0
  | 101 => route I 1 1
  | 102 => route I 1 2
  | 103 => route I 1 3
  | 104 => route I 1 4
  | 105 => own I 1 0
  | 106 => own I 1 1
  | 107 => own I 1 2
  | 108 => own I 1 3
  | 109 => own I 1 4
  | 110 => own I 1 5
  | 111 => own I 1 6
  | 112 => own I 1 7
  | 113 => own I 1 8
  | 114 => edge I 0 0
  | 115 => edge I 0 1
  | 116 => edge I 0 2
  | 117 => edge I 0 3
  | 118 => edge I 0 4
  | 119 => route I 2 0
  | 120 => route I 2 1
  | 121 => route I 2 2
  | 122 => route I 2 3
  | 123 => route I 2 4
  | 124 => own I 2 0
  | 125 => own I 2 1
  | 126 => own I 2 2
  | 127 => own I 2 3
  | 128 => own I 2 4
  | 129 => own I 2 5
  | 130 => own I 2 6
  | 131 => own I 2 7
  | 132 => own I 2 8
  | 133 => route I 3 0
  | 134 => route I 3 1
  | 135 => route I 3 2
  | 136 => route I 3 3
  | 137 => route I 3 4
  | 138 => own I 3 0
  | 139 => own I 3 1
  | 140 => own I 3 2
  | 141 => own I 3 3
  | 142 => own I 3 4
  | 143 => own I 3 5
  | 144 => own I 3 6
  | 145 => own I 3 7
  | 146 => own I 3 8
  | 147 => route I 4 0
  | 148 => route I 4 1
  | 149 => route I 4 2
  | 150 => route I 4 3
  | 151 => route I 4 4
  | 152 => own I 4 0
  | 153 => own I 4 1
  | 154 => own I 4 2
  | 155 => own I 4 3
  | 156 => own I 4 4
  | 157 => own I 4 5
  | 158 => own I 4 6
  | 159 => own I 4 7
  | 160 => own I 4 8
  | 161 => route I 5 0
  | 162 => route I 5 1
  | 163 => route I 5 2
  | 164 => route I 5 3
  | 165 => route I 5 4
  | 166 => own I 5 0
  | 167 => own I 5 1
  | 168 => own I 5 2
  | 169 => own I 5 3
  | 170 => own I 5 4
  | 171 => own I 5 5
  | 172 => own I 5 6
  | 173 => own I 5 7
  | 174 => own I 5 8
  | 175 => route I 6 0
  | 176 => route I 6 1
  | 177 => route I 6 2
  | 178 => route I 6 3
  | 179 => route I 6 4
  | 180 => own I 6 0
  | 181 => own I 6 1
  | 182 => own I 6 2
  | 183 => own I 6 3
  | 184 => own I 6 4
  | 185 => own I 6 5
  | 186 => own I 6 6
  | 187 => own I 6 7
  | 188 => own I 6 8
  | 189 => route I 7 0
  | 190 => route I 7 1
  | 191 => route I 7 2
  | 192 => route I 7 3
  | 193 => route I 7 4
  | 194 => own I 7 0
  | 195 => own I 7 1
  | 196 => own I 7 2
  | 197 => own I 7 3
  | 198 => own I 7 4
  | 199 => own I 7 5
  | 200 => own I 7 6
  | 201 => own I 7 7
  | 202 => own I 7 8
  | 203 => route I 8 0
  | 204 => route I 8 1
  | 205 => route I 8 2
  | 206 => route I 8 3
  | 207 => route I 8 4
  | 208 => own I 8 0
  | 209 => own I 8 1
  | 210 => own I 8 2
  | 211 => own I 8 3
  | 212 => own I 8 4
  | 213 => own I 8 5
  | 214 => own I 8 6
  | 215 => own I 8 7
  | 216 => own I 8 8
  | 217 => (I.w 0).val = (m.target (I.x 5))
  | 218 => (I.w 0).val = (m.target (I.x 6))
  | 219 => (I.w 0).val = (m.target (I.x 7))
  | 220 => (I.w 0).val = (m.target (I.x 8))
  | 221 => (I.w 1).val = (m.target (I.x 5))
  | 222 => (I.w 1).val = (m.target (I.x 6))
  | 223 => (I.w 1).val = (m.target (I.x 7))
  | 224 => (I.w 1).val = (m.target (I.x 8))
  | 225 => (I.w 2).val = (m.target (I.x 5))
  | 226 => (I.w 2).val = (m.target (I.x 6))
  | 227 => (I.w 2).val = (m.target (I.x 7))
  | 228 => (I.w 2).val = (m.target (I.x 8))
  | 229 => (I.w 3).val = (m.target (I.x 5))
  | 230 => (I.w 3).val = (m.target (I.x 6))
  | 231 => (I.w 3).val = (m.target (I.x 7))
  | 232 => (I.w 3).val = (m.target (I.x 8))
  | 233 => (I.w 4).val = (m.target (I.x 5))
  | 234 => (I.w 4).val = (m.target (I.x 6))
  | 235 => (I.w 4).val = (m.target (I.x 7))
  | 236 => (I.w 4).val = (m.target (I.x 8))
  | 237 => (m.target (I.x 0)) = (m.target (I.x 5))
  | 238 => (m.target (I.x 0)) = (m.target (I.x 6))
  | 239 => (m.target (I.x 0)) = (m.target (I.x 7))
  | 240 => (m.target (I.x 0)) = (m.target (I.x 8))
  | 241 => (m.target (I.x 1)) = (m.target (I.x 5))
  | 242 => (m.target (I.x 1)) = (m.target (I.x 6))
  | 243 => (m.target (I.x 1)) = (m.target (I.x 7))
  | 244 => (m.target (I.x 1)) = (m.target (I.x 8))
  | 245 => (m.target (I.x 2)) = (m.target (I.x 5))
  | 246 => (m.target (I.x 2)) = (m.target (I.x 6))
  | 247 => (m.target (I.x 2)) = (m.target (I.x 7))
  | 248 => (m.target (I.x 2)) = (m.target (I.x 8))
  | 249 => (m.target (I.x 3)) = (m.target (I.x 5))
  | 250 => (m.target (I.x 3)) = (m.target (I.x 6))
  | 251 => (m.target (I.x 3)) = (m.target (I.x 7))
  | 252 => (m.target (I.x 3)) = (m.target (I.x 8))
  | 253 => (m.target (I.x 4)) = (m.target (I.x 5))
  | 254 => (m.target (I.x 4)) = (m.target (I.x 6))
  | 255 => (m.target (I.x 4)) = (m.target (I.x 7))
  | 256 => (m.target (I.x 4)) = (m.target (I.x 8))
  | 257 => (m.target (I.x 5)) = (m.target (I.x 6))
  | 258 => (m.target (I.x 5)) = (m.target (I.x 7))
  | 259 => (m.target (I.x 5)) = (m.target (I.x 8))
  | 260 => (m.target (I.x 6)) = (m.target (I.x 7))
  | 261 => (m.target (I.x 6)) = (m.target (I.x 8))
  | 262 => (m.target (I.x 7)) = (m.target (I.x 8))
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

end Cached8101.NO9Trace
