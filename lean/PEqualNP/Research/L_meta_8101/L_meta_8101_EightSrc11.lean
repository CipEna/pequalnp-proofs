import PEqualNP.Research.L_meta_8101.L_meta_8101_EightVal
namespace Cached8101.EightSquare
set_option linter.unusedVariables false
theorem group44 (m : Model) (pick : Bool → Fin 4 → Fin 4) (h : Ordered m pick) : Input44 (value m pick) := by
  classical
  exact {
    c6045 := ((h.rules.supply true 6 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6053 := ((h.rules.supply true 6 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6063 := ((h.rules.supply true 6 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6071 := ((h.rules.supply true 6 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6072 := fourList (h.rules.incoming true 7)
    c6127 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6128 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.1))))))))))))
    c6129 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6130 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6131 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.1))))))))))))
    c6132 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6133 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6134 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.1))))))))))))
    c6135 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6136 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6138 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6144 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6145 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6147 := ((h.rules.supply true 7 0 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6154 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6157 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6163 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6172 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6173 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.1))))))))))))
    c6174 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6175 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6177 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6178 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6179 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.1))))))))))))
    c6180 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6181 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6183 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6201 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6207 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6208 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6210 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6211 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6219 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6222 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6226 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6228 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6232 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6234 := ((h.rules.supply true 7 1 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6235 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6236 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.1))))))))))))
    c6238 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6241 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6242 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.1))))))))))))
    c6243 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6244 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6246 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6249 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6250 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6252 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6253 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6254 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.1))))))))))))
    c6255 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6256 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6259 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6261 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6282 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6283 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6289 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6291 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6292 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6295 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6297 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6307 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6309 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6310 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6312 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6313 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6314 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.1))))))))))))
    c6315 := ((h.rules.supply true 7 2 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6322 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6323 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.1))))))))))))
    c6325 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6334 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6336 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6337 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
  }
theorem group45 (m : Model) (pick : Bool → Fin 4 → Fin 4) (h : Ordered m pick) : Input45 (value m pick) := by
  classical
  exact {
    c6339 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6340 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.1))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6370 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6376 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6384 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.1)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6388 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.1))))))))))))
    c6390 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6393 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.1))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6396 := ((h.rules.supply true 7 3 (by decide)).elim Or.inl (fun v => (Or.elim (fourList v) (fun h => (Or.inr (Or.inl h.2.2))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h.2.2)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h.2.2))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail.2.2))))))))))))
    c6397 := if e : pick true 0 = 0 then Or.inr (goodAt h e).1 else Or.inl e
    c6398 := if e : pick true 0 = 0 then (if ht : m.client true 1 0 then Or.inr (Or.inr ((goodAt h e).2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6399 := if e : pick true 0 = 0 then (if ht : m.client true 2 0 then Or.inr (Or.inr ((goodAt h e).2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6400 := if e : pick true 0 = 0 then (if ht : m.client true 3 0 then Or.inr (Or.inr ((goodAt h e).2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6401 := if e : pick true 0 = 0 then (if ht : m.client true 4 0 then Or.inr (Or.inr ((goodAt h e).2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6402 := if e : pick true 0 = 0 then (if ht : m.client true 5 0 then Or.inr (Or.inr ((goodAt h e).2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6403 := if e : pick true 0 = 0 then (if ht : m.client true 6 0 then Or.inr (Or.inr ((goodAt h e).2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6404 := if e : pick true 0 = 0 then (if ht : m.client true 7 0 then Or.inr (Or.inr ((goodAt h e).2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6429 := fourList (p := fun r => pick true 0 = r) ⟨_,rfl⟩
    c6430 := if e : pick true 1 = 0 then Or.inr (goodAt h e).1 else Or.inl e
    c6431 := if e : pick true 1 = 0 then (if ht : m.client true 0 0 then Or.inr (Or.inr ((goodAt h e).2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6432 := if e : pick true 1 = 0 then (if ht : m.client true 2 0 then Or.inr (Or.inr ((goodAt h e).2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6433 := if e : pick true 1 = 0 then (if ht : m.client true 3 0 then Or.inr (Or.inr ((goodAt h e).2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6434 := if e : pick true 1 = 0 then (if ht : m.client true 4 0 then Or.inr (Or.inr ((goodAt h e).2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6435 := if e : pick true 1 = 0 then (if ht : m.client true 5 0 then Or.inr (Or.inr ((goodAt h e).2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6436 := if e : pick true 1 = 0 then (if ht : m.client true 6 0 then Or.inr (Or.inr ((goodAt h e).2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6437 := if e : pick true 1 = 0 then (if ht : m.client true 7 0 then Or.inr (Or.inr ((goodAt h e).2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6438 := if e : pick true 1 = 1 then Or.inr (goodAt h e).1 else Or.inl e
    c6439 := if e : pick true 1 = 1 then (if ht : m.client true 0 1 then Or.inr (Or.inr ((goodAt h e).2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6440 := if e : pick true 1 = 1 then (if ht : m.client true 2 1 then Or.inr (Or.inr ((goodAt h e).2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6441 := if e : pick true 1 = 1 then (if ht : m.client true 3 1 then Or.inr (Or.inr ((goodAt h e).2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6442 := if e : pick true 1 = 1 then (if ht : m.client true 4 1 then Or.inr (Or.inr ((goodAt h e).2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6443 := if e : pick true 1 = 1 then (if ht : m.client true 5 1 then Or.inr (Or.inr ((goodAt h e).2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6444 := if e : pick true 1 = 1 then (if ht : m.client true 6 1 then Or.inr (Or.inr ((goodAt h e).2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6445 := if e : pick true 1 = 1 then (if ht : m.client true 7 1 then Or.inr (Or.inr ((goodAt h e).2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6462 := fourList (p := fun r => pick true 1 = r) ⟨_,rfl⟩
    c6463 := if e : pick true 2 = 0 then Or.inr (goodAt h e).1 else Or.inl e
    c6464 := if e : pick true 2 = 0 then (if ht : m.client true 0 0 then Or.inr (Or.inr ((goodAt h e).2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6465 := if e : pick true 2 = 0 then (if ht : m.client true 1 0 then Or.inr (Or.inr ((goodAt h e).2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6466 := if e : pick true 2 = 0 then (if ht : m.client true 3 0 then Or.inr (Or.inr ((goodAt h e).2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6467 := if e : pick true 2 = 0 then (if ht : m.client true 4 0 then Or.inr (Or.inr ((goodAt h e).2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6468 := if e : pick true 2 = 0 then (if ht : m.client true 5 0 then Or.inr (Or.inr ((goodAt h e).2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6469 := if e : pick true 2 = 0 then (if ht : m.client true 6 0 then Or.inr (Or.inr ((goodAt h e).2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6471 := if e : pick true 2 = 1 then Or.inr (goodAt h e).1 else Or.inl e
    c6472 := if e : pick true 2 = 1 then (if ht : m.client true 0 1 then Or.inr (Or.inr ((goodAt h e).2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6473 := if e : pick true 2 = 1 then (if ht : m.client true 1 1 then Or.inr (Or.inr ((goodAt h e).2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6474 := if e : pick true 2 = 1 then (if ht : m.client true 3 1 then Or.inr (Or.inr ((goodAt h e).2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6475 := if e : pick true 2 = 1 then (if ht : m.client true 4 1 then Or.inr (Or.inr ((goodAt h e).2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6476 := if e : pick true 2 = 1 then (if ht : m.client true 5 1 then Or.inr (Or.inr ((goodAt h e).2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6477 := if e : pick true 2 = 1 then (if ht : m.client true 6 1 then Or.inr (Or.inr ((goodAt h e).2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6478 := if e : pick true 2 = 1 then (if ht : m.client true 7 1 then Or.inr (Or.inr ((goodAt h e).2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6479 := if e : pick true 2 = 2 then Or.inr (goodAt h e).1 else Or.inl e
    c6480 := if e : pick true 2 = 2 then (if ht : m.client true 0 2 then Or.inr (Or.inr ((goodAt h e).2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6481 := if e : pick true 2 = 2 then (if ht : m.client true 1 2 then Or.inr (Or.inr ((goodAt h e).2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6482 := if e : pick true 2 = 2 then (if ht : m.client true 3 2 then Or.inr (Or.inr ((goodAt h e).2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6483 := if e : pick true 2 = 2 then (if ht : m.client true 4 2 then Or.inr (Or.inr ((goodAt h e).2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6484 := if e : pick true 2 = 2 then (if ht : m.client true 5 2 then Or.inr (Or.inr ((goodAt h e).2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6485 := if e : pick true 2 = 2 then (if ht : m.client true 6 2 then Or.inr (Or.inr ((goodAt h e).2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6486 := if e : pick true 2 = 2 then (if ht : m.client true 7 2 then Or.inr (Or.inr ((goodAt h e).2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6495 := fourList (p := fun r => pick true 2 = r) ⟨_,rfl⟩
    c6496 := if e : pick true 3 = 0 then Or.inr (goodAt h e).1 else Or.inl e
    c6497 := if e : pick true 3 = 0 then (if ht : m.client true 0 0 then Or.inr (Or.inr ((goodAt h e).2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6498 := if e : pick true 3 = 0 then (if ht : m.client true 1 0 then Or.inr (Or.inr ((goodAt h e).2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6499 := if e : pick true 3 = 0 then (if ht : m.client true 2 0 then Or.inr (Or.inr ((goodAt h e).2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6500 := if e : pick true 3 = 0 then (if ht : m.client true 4 0 then Or.inr (Or.inr ((goodAt h e).2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6501 := if e : pick true 3 = 0 then (if ht : m.client true 5 0 then Or.inr (Or.inr ((goodAt h e).2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6502 := if e : pick true 3 = 0 then (if ht : m.client true 6 0 then Or.inr (Or.inr ((goodAt h e).2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6503 := if e : pick true 3 = 0 then (if ht : m.client true 7 0 then Or.inr (Or.inr ((goodAt h e).2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6504 := if e : pick true 3 = 1 then Or.inr (goodAt h e).1 else Or.inl e
    c6505 := if e : pick true 3 = 1 then (if ht : m.client true 0 1 then Or.inr (Or.inr ((goodAt h e).2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6506 := if e : pick true 3 = 1 then (if ht : m.client true 1 1 then Or.inr (Or.inr ((goodAt h e).2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6507 := if e : pick true 3 = 1 then (if ht : m.client true 2 1 then Or.inr (Or.inr ((goodAt h e).2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6508 := if e : pick true 3 = 1 then (if ht : m.client true 4 1 then Or.inr (Or.inr ((goodAt h e).2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6509 := if e : pick true 3 = 1 then (if ht : m.client true 5 1 then Or.inr (Or.inr ((goodAt h e).2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6510 := if e : pick true 3 = 1 then (if ht : m.client true 6 1 then Or.inr (Or.inr ((goodAt h e).2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6511 := if e : pick true 3 = 1 then (if ht : m.client true 7 1 then Or.inr (Or.inr ((goodAt h e).2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6512 := if e : pick true 3 = 2 then Or.inr (goodAt h e).1 else Or.inl e
    c6513 := if e : pick true 3 = 2 then (if ht : m.client true 0 2 then Or.inr (Or.inr ((goodAt h e).2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6514 := if e : pick true 3 = 2 then (if ht : m.client true 1 2 then Or.inr (Or.inr ((goodAt h e).2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6515 := if e : pick true 3 = 2 then (if ht : m.client true 2 2 then Or.inr (Or.inr ((goodAt h e).2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6516 := if e : pick true 3 = 2 then (if ht : m.client true 4 2 then Or.inr (Or.inr ((goodAt h e).2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
  }
theorem group46 (m : Model) (pick : Bool → Fin 4 → Fin 4) (h : Ordered m pick) : Input46 (value m pick) := by
  classical
  exact {
    c6517 := if e : pick true 3 = 2 then (if ht : m.client true 5 2 then Or.inr (Or.inr ((goodAt h e).2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6518 := if e : pick true 3 = 2 then (if ht : m.client true 6 2 then Or.inr (Or.inr ((goodAt h e).2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6519 := if e : pick true 3 = 2 then (if ht : m.client true 7 2 then Or.inr (Or.inr ((goodAt h e).2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6520 := if e : pick true 3 = 3 then Or.inr (goodAt h e).1 else Or.inl e
    c6521 := if e : pick true 3 = 3 then (if ht : m.client true 0 3 then Or.inr (Or.inr ((goodAt h e).2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6522 := if e : pick true 3 = 3 then (if ht : m.client true 1 3 then Or.inr (Or.inr ((goodAt h e).2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6523 := if e : pick true 3 = 3 then (if ht : m.client true 2 3 then Or.inr (Or.inr ((goodAt h e).2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6524 := if e : pick true 3 = 3 then (if ht : m.client true 4 3 then Or.inr (Or.inr ((goodAt h e).2.2 4 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6525 := if e : pick true 3 = 3 then (if ht : m.client true 5 3 then Or.inr (Or.inr ((goodAt h e).2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6526 := if e : pick true 3 = 3 then (if ht : m.client true 6 3 then Or.inr (Or.inr ((goodAt h e).2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6527 := if e : pick true 3 = 3 then (if ht : m.client true 7 3 then Or.inr (Or.inr ((goodAt h e).2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6528 := fourList (p := fun r => pick true 3 = r) ⟨_,rfl⟩
    c6529 := if e : good m true 4 0 0 then Or.inr e.1 else Or.inl e
    c6530 := if e : good m true 4 0 0 then (if ht : m.client true 0 0 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6537 := if e : good m true 4 0 1 then Or.inr e.1 else Or.inl e
    c6538 := if e : good m true 4 0 1 then (if ht : m.client true 0 1 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6539 := if e : good m true 4 0 1 then (if ht : m.client true 1 1 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6540 := if e : good m true 4 0 1 then (if ht : m.client true 2 1 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6541 := if e : good m true 4 0 1 then (if ht : m.client true 3 1 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6542 := if e : good m true 4 0 1 then (if ht : m.client true 5 1 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6543 := if e : good m true 4 0 1 then (if ht : m.client true 6 1 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6544 := if e : good m true 4 0 1 then (if ht : m.client true 7 1 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6545 := if e : good m true 4 0 2 then Or.inr e.1 else Or.inl e
    c6546 := if e : good m true 4 0 2 then (if ht : m.client true 0 2 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6547 := if e : good m true 4 0 2 then (if ht : m.client true 1 2 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6548 := if e : good m true 4 0 2 then (if ht : m.client true 2 2 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6549 := if e : good m true 4 0 2 then (if ht : m.client true 3 2 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6550 := if e : good m true 4 0 2 then (if ht : m.client true 5 2 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6551 := if e : good m true 4 0 2 then (if ht : m.client true 6 2 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6552 := if e : good m true 4 0 2 then (if ht : m.client true 7 2 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6553 := if e : good m true 4 0 3 then Or.inr e.1 else Or.inl e
    c6554 := if e : good m true 4 0 3 then (if ht : m.client true 0 3 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6555 := if e : good m true 4 0 3 then (if ht : m.client true 1 3 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6556 := if e : good m true 4 0 3 then (if ht : m.client true 2 3 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6557 := if e : good m true 4 0 3 then (if ht : m.client true 3 3 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6558 := if e : good m true 4 0 3 then (if ht : m.client true 5 3 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6559 := if e : good m true 4 0 3 then (if ht : m.client true 6 3 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6560 := if e : good m true 4 0 3 then (if ht : m.client true 7 3 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6561 := if e : m.client false 0 0 then (Or.elim (fourList (h.rules.untagged true 0 0 e)) (fun h => (Or.inr (Or.inl h))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail)))))))))) else Or.inl e
    c6562 := if e : good m true 4 1 0 then Or.inr e.1 else Or.inl e
    c6564 := if e : good m true 4 1 0 then (if ht : m.client true 1 0 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6565 := if e : good m true 4 1 0 then (if ht : m.client true 2 0 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6566 := if e : good m true 4 1 0 then (if ht : m.client true 3 0 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6567 := if e : good m true 4 1 0 then (if ht : m.client true 5 0 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6570 := if e : good m true 4 1 1 then Or.inr e.1 else Or.inl e
    c6572 := if e : good m true 4 1 1 then (if ht : m.client true 1 1 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6573 := if e : good m true 4 1 1 then (if ht : m.client true 2 1 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6574 := if e : good m true 4 1 1 then (if ht : m.client true 3 1 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6578 := if e : good m true 4 1 2 then Or.inr e.1 else Or.inl e
    c6580 := if e : good m true 4 1 2 then (if ht : m.client true 1 2 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6581 := if e : good m true 4 1 2 then (if ht : m.client true 2 2 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6582 := if e : good m true 4 1 2 then (if ht : m.client true 3 2 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6583 := if e : good m true 4 1 2 then (if ht : m.client true 5 2 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6584 := if e : good m true 4 1 2 then (if ht : m.client true 6 2 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6585 := if e : good m true 4 1 2 then (if ht : m.client true 7 2 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6586 := if e : good m true 4 1 3 then Or.inr e.1 else Or.inl e
    c6588 := if e : good m true 4 1 3 then (if ht : m.client true 1 3 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6589 := if e : good m true 4 1 3 then (if ht : m.client true 2 3 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6590 := if e : good m true 4 1 3 then (if ht : m.client true 3 3 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6591 := if e : good m true 4 1 3 then (if ht : m.client true 5 3 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6592 := if e : good m true 4 1 3 then (if ht : m.client true 6 3 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6593 := if e : good m true 4 1 3 then (if ht : m.client true 7 3 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6594 := if e : m.client false 1 0 then (Or.elim (fourList (h.rules.untagged true 0 1 e)) (fun h => (Or.inr (Or.inl h))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail)))))))))) else Or.inl e
    c6595 := if e : good m true 4 2 0 then Or.inr e.1 else Or.inl e
    c6596 := if e : good m true 4 2 0 then (if ht : m.client true 0 0 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6597 := if e : good m true 4 2 0 then (if ht : m.client true 1 0 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6598 := if e : good m true 4 2 0 then (if ht : m.client true 2 0 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6599 := if e : good m true 4 2 0 then (if ht : m.client true 3 0 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6600 := if e : good m true 4 2 0 then (if ht : m.client true 5 0 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6601 := if e : good m true 4 2 0 then (if ht : m.client true 6 0 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6602 := if e : good m true 4 2 0 then (if ht : m.client true 7 0 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6603 := if e : good m true 4 2 1 then Or.inr e.1 else Or.inl e
    c6604 := if e : good m true 4 2 1 then (if ht : m.client true 0 1 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6605 := if e : good m true 4 2 1 then (if ht : m.client true 1 1 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6606 := if e : good m true 4 2 1 then (if ht : m.client true 2 1 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6607 := if e : good m true 4 2 1 then (if ht : m.client true 3 1 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6608 := if e : good m true 4 2 1 then (if ht : m.client true 5 1 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6611 := if e : good m true 4 2 2 then Or.inr e.1 else Or.inl e
    c6612 := if e : good m true 4 2 2 then (if ht : m.client true 0 2 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6613 := if e : good m true 4 2 2 then (if ht : m.client true 1 2 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
  }
theorem group47 (m : Model) (pick : Bool → Fin 4 → Fin 4) (h : Ordered m pick) : Input47 (value m pick) := by
  classical
  exact {
    c6614 := if e : good m true 4 2 2 then (if ht : m.client true 2 2 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6615 := if e : good m true 4 2 2 then (if ht : m.client true 3 2 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6616 := if e : good m true 4 2 2 then (if ht : m.client true 5 2 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6617 := if e : good m true 4 2 2 then (if ht : m.client true 6 2 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6618 := if e : good m true 4 2 2 then (if ht : m.client true 7 2 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6619 := if e : good m true 4 2 3 then Or.inr e.1 else Or.inl e
    c6620 := if e : good m true 4 2 3 then (if ht : m.client true 0 3 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6621 := if e : good m true 4 2 3 then (if ht : m.client true 1 3 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6622 := if e : good m true 4 2 3 then (if ht : m.client true 2 3 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6623 := if e : good m true 4 2 3 then (if ht : m.client true 3 3 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6624 := if e : good m true 4 2 3 then (if ht : m.client true 5 3 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6625 := if e : good m true 4 2 3 then (if ht : m.client true 6 3 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6626 := if e : good m true 4 2 3 then (if ht : m.client true 7 3 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6627 := if e : m.client false 2 0 then (Or.elim (fourList (h.rules.untagged true 0 2 e)) (fun h => (Or.inr (Or.inl h))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail)))))))))) else Or.inl e
    c6628 := if e : good m true 4 3 0 then Or.inr e.1 else Or.inl e
    c6629 := if e : good m true 4 3 0 then (if ht : m.client true 0 0 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6630 := if e : good m true 4 3 0 then (if ht : m.client true 1 0 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6631 := if e : good m true 4 3 0 then (if ht : m.client true 2 0 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6632 := if e : good m true 4 3 0 then (if ht : m.client true 3 0 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6636 := if e : good m true 4 3 1 then Or.inr e.1 else Or.inl e
    c6638 := if e : good m true 4 3 1 then (if ht : m.client true 1 1 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6639 := if e : good m true 4 3 1 then (if ht : m.client true 2 1 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6640 := if e : good m true 4 3 1 then (if ht : m.client true 3 1 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6644 := if e : good m true 4 3 2 then Or.inr e.1 else Or.inl e
    c6646 := if e : good m true 4 3 2 then (if ht : m.client true 1 2 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6647 := if e : good m true 4 3 2 then (if ht : m.client true 2 2 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6648 := if e : good m true 4 3 2 then (if ht : m.client true 3 2 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6649 := if e : good m true 4 3 2 then (if ht : m.client true 5 2 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6651 := if e : good m true 4 3 2 then (if ht : m.client true 7 2 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6652 := if e : good m true 4 3 3 then Or.inr e.1 else Or.inl e
    c6653 := if e : good m true 4 3 3 then (if ht : m.client true 0 3 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6654 := if e : good m true 4 3 3 then (if ht : m.client true 1 3 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6655 := if e : good m true 4 3 3 then (if ht : m.client true 2 3 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6656 := if e : good m true 4 3 3 then (if ht : m.client true 3 3 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6657 := if e : good m true 4 3 3 then (if ht : m.client true 5 3 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6658 := if e : good m true 4 3 3 then (if ht : m.client true 6 3 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6659 := if e : good m true 4 3 3 then (if ht : m.client true 7 3 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6660 := if e : m.client false 3 0 then (Or.elim (fourList (h.rules.untagged true 0 3 e)) (fun h => (Or.inr (Or.inl h))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h)))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun tail => (Or.inr (Or.inr (Or.inr (Or.inr tail)))))))))) else Or.inl e
    c6661 := if e : good m true 4 4 1 then Or.inr e.1 else Or.inl e
    c6663 := if e : good m true 4 4 1 then (if ht : m.client true 1 1 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6664 := if e : good m true 4 4 1 then (if ht : m.client true 2 1 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6665 := if e : good m true 4 4 1 then (if ht : m.client true 3 1 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6669 := if e : good m true 4 4 2 then Or.inr e.1 else Or.inl e
    c6670 := if e : good m true 4 4 2 then (if ht : m.client true 0 2 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6671 := if e : good m true 4 4 2 then (if ht : m.client true 1 2 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6672 := if e : good m true 4 4 2 then (if ht : m.client true 2 2 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6673 := if e : good m true 4 4 2 then (if ht : m.client true 3 2 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6674 := if e : good m true 4 4 2 then (if ht : m.client true 5 2 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6675 := if e : good m true 4 4 2 then (if ht : m.client true 6 2 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6676 := if e : good m true 4 4 2 then (if ht : m.client true 7 2 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6677 := if e : good m true 4 4 3 then Or.inr e.1 else Or.inl e
    c6678 := if e : good m true 4 4 3 then (if ht : m.client true 0 3 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6679 := if e : good m true 4 4 3 then (if ht : m.client true 1 3 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6680 := if e : good m true 4 4 3 then (if ht : m.client true 2 3 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6681 := if e : good m true 4 4 3 then (if ht : m.client true 3 3 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6683 := if e : good m true 4 4 3 then (if ht : m.client true 6 3 then Or.inr (Or.inr (e.2.2 6 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6684 := if e : good m true 4 4 3 then (if ht : m.client true 7 3 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6685 := if e : m.client false 4 0 then (Or.elim (fourList (h.rules.untagged true 0 4 e)) (fun h => (False.elim (h.2.1 rfl))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inl h))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h)))) (fun tail => (Or.inr (Or.inr (Or.inr tail))))))))) else Or.inl e
    c6686 := if e : good m true 4 5 0 then Or.inr e.1 else Or.inl e
    c6687 := if e : good m true 4 5 0 then (if ht : m.client true 0 0 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6688 := if e : good m true 4 5 0 then (if ht : m.client true 1 0 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6689 := if e : good m true 4 5 0 then (if ht : m.client true 2 0 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6690 := if e : good m true 4 5 0 then (if ht : m.client true 3 0 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6694 := if e : good m true 4 5 2 then Or.inr e.1 else Or.inl e
    c6695 := if e : good m true 4 5 2 then (if ht : m.client true 0 2 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6696 := if e : good m true 4 5 2 then (if ht : m.client true 1 2 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6697 := if e : good m true 4 5 2 then (if ht : m.client true 2 2 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6698 := if e : good m true 4 5 2 then (if ht : m.client true 3 2 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6699 := if e : good m true 4 5 2 then (if ht : m.client true 5 2 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6702 := if e : good m true 4 5 3 then Or.inr e.1 else Or.inl e
    c6704 := if e : good m true 4 5 3 then (if ht : m.client true 1 3 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6705 := if e : good m true 4 5 3 then (if ht : m.client true 2 3 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6706 := if e : good m true 4 5 3 then (if ht : m.client true 3 3 then Or.inr (Or.inr (e.2.2 3 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6707 := if e : good m true 4 5 3 then (if ht : m.client true 5 3 then Or.inr (Or.inr (e.2.2 5 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6709 := if e : good m true 4 5 3 then (if ht : m.client true 7 3 then Or.inr (Or.inr (e.2.2 7 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6710 := if e : m.client false 5 0 then (Or.elim (fourList (h.rules.untagged true 0 5 e)) (fun h => (Or.inr (Or.inl h))) (fun tail => (Or.elim tail (fun h => (False.elim (h.2.1 rfl))) (fun tail => (Or.elim tail (fun h => (Or.inr (Or.inr (Or.inl h)))) (fun tail => (Or.inr (Or.inr (Or.inr tail))))))))) else Or.inl e
    c6711 := if e : good m true 4 6 0 then Or.inr e.1 else Or.inl e
    c6712 := if e : good m true 4 6 0 then (if ht : m.client true 0 0 then Or.inr (Or.inr (e.2.2 0 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6713 := if e : good m true 4 6 0 then (if ht : m.client true 1 0 then Or.inr (Or.inr (e.2.2 1 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
    c6714 := if e : good m true 4 6 0 then (if ht : m.client true 2 0 then Or.inr (Or.inr (e.2.2 2 (by decide) ht)) else Or.inr (Or.inl ht)) else Or.inl e
  }
end Cached8101.EightSquare
