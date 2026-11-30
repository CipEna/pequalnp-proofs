import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8Value
namespace Cached8101.OS8Trace
open Restricted Restricted.EightCuts
set_option maxRecDepth 8000
theorem rules18 {c} {m : EightWindow c} (I : EightIndex m) : Input18 (value I) := by
  classical
  exact {
    c2198 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2199 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2203 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 2 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2204 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 2 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2205 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 2 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2206 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 2 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2207 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 2 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2208 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 2 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2210 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 3 1 (by decide) h0 h1))
    c2211 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 3 2 (by decide) h0 h1))
    c2212 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 3 3 (by decide) h0 h1))
    c2217 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 3 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2219 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 3 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2221 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 3 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2223 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 3 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2225 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2226 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2227 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2229 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2230 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2231 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2232 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2233 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2234 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2235 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2236 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2239 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 3 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2241 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 3 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2242 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 3 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2243 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 3 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2244 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 3 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2246 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 4 1 (by decide) h0 h1))
    c2247 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 4 2 (by decide) h0 h1))
    c2248 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 4 3 (by decide) h0 h1))
    c2249 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2251 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2252 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 4 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2254 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2255 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2257 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2259 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2260 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2261 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2262 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2263 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2264 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2265 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2266 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2267 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2268 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2269 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2270 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2271 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2272 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2275 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 4 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2276 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 4 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2277 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 4 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2278 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 4 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2279 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 4 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2280 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 4 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2282 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 5 1 (by decide) h0 h1))
    c2283 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 5 2 (by decide) h0 h1))
    c2284 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 5 3 (by decide) h0 h1))
    c2289 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2290 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2293 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2294 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2295 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2297 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2298 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2299 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2300 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2301 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2302 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2303 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2304 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2305 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2306 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2307 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2308 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
  }
theorem rules19 {c} {m : EightWindow c} (I : EightIndex m) : Input19 (value I) := by
  classical
  exact {
    c2311 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 5 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2312 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 5 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2313 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 5 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2314 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 5 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2315 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 5 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2316 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 5 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2318 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 7 1 (by decide) h0 h1))
    c2319 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 7 2 (by decide) h0 h1))
    c2320 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 6 7 3 (by decide) h0 h1))
    c2321 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 7 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2333 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 6 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2334 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2335 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 6 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2338 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2340 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2342 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 6 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2344 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 6 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2345 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 7 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2347 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 7 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2349 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2350 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2351 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 7 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2352 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 6 7 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2353 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ back I 7 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 7) ((I.pair 7 _).mpr (.inl rfl))))
    c2354 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,2} 7 (collect3 0 1 2 h0 h1 h2))) (by decide))
    c2355 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,3} 7 (collect3 0 1 3 h0 h1 h2))) (by decide))
    c2356 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,2,3} 7 (collect3 0 2 3 h0 h1 h2))) (by decide))
    c2357 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {1,2,3} 7 (collect3 1 2 3 h0 h1 h2))) (by decide))
    c2358 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ route I 7 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 7) rfl))
    c2361 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c2362 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 2) (h0.symm.trans h1))
    c2363 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c2364 := cutNN (fun h0 h1 => (by decide : (2 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c2365 := cutNP (fun h0 h1 => h1 ((I.pair 7 0).mpr (.inl h0.symm)))
    c2366 := cutNP (fun h0 h1 => h1 ((I.pair 7 1).mpr (.inl h0.symm)))
    c2367 := cutNP (fun h0 h1 => h1 ((I.pair 7 2).mpr (.inl h0.symm)))
    c2368 := cutNP (fun h0 h1 => h1 ((I.pair 7 3).mpr (.inl h0.symm)))
    c2369 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,4} (v := m.target (I.x 7)) (collect5 0 1 2 3 4 h0 h1 h2 h3 h4))) (by decide))
    c2370 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,5} (v := m.target (I.x 7)) (collect5 0 1 2 3 5 h0 h1 h2 h3 h4))) (by decide))
    c2376 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,5,6} (v := m.target (I.x 7)) (collect5 0 1 2 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2378 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,6,7} (v := m.target (I.x 7)) (collect5 0 1 2 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2379 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,4,5} (v := m.target (I.x 7)) (collect5 0 1 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c2380 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,4,6} (v := m.target (I.x 7)) (collect5 0 1 3 4 6 h0 h1 h2 h3 h4))) (by decide))
    c2382 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,5,6} (v := m.target (I.x 7)) (collect5 0 1 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2384 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,6,7} (v := m.target (I.x 7)) (collect5 0 1 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2385 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,5,6} (v := m.target (I.x 7)) (collect5 0 1 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2387 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,6,7} (v := m.target (I.x 7)) (collect5 0 1 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2388 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,5,6,7} (v := m.target (I.x 7)) (collect5 0 1 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2389 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,4,5} (v := m.target (I.x 7)) (collect5 0 2 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c2390 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,4,6} (v := m.target (I.x 7)) (collect5 0 2 3 4 6 h0 h1 h2 h3 h4))) (by decide))
    c2392 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,5,6} (v := m.target (I.x 7)) (collect5 0 2 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2394 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,6,7} (v := m.target (I.x 7)) (collect5 0 2 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2395 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,4,5,6} (v := m.target (I.x 7)) (collect5 0 2 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2397 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,4,6,7} (v := m.target (I.x 7)) (collect5 0 2 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2398 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,5,6,7} (v := m.target (I.x 7)) (collect5 0 2 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2399 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,4,5,6} (v := m.target (I.x 7)) (collect5 0 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2401 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,4,6,7} (v := m.target (I.x 7)) (collect5 0 3 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2402 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,5,6,7} (v := m.target (I.x 7)) (collect5 0 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2403 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,4,5,6,7} (v := m.target (I.x 7)) (collect5 0 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2404 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,4,5} (v := m.target (I.x 7)) (collect5 1 2 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c2405 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,4,6} (v := m.target (I.x 7)) (collect5 1 2 3 4 6 h0 h1 h2 h3 h4))) (by decide))
    c2407 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,5,6} (v := m.target (I.x 7)) (collect5 1 2 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2408 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,5,7} (v := m.target (I.x 7)) (collect5 1 2 3 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2409 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,6,7} (v := m.target (I.x 7)) (collect5 1 2 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2410 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,4,5,6} (v := m.target (I.x 7)) (collect5 1 2 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2411 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,4,5,7} (v := m.target (I.x 7)) (collect5 1 2 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2412 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,4,6,7} (v := m.target (I.x 7)) (collect5 1 2 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2413 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,5,6,7} (v := m.target (I.x 7)) (collect5 1 2 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2414 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,4,5,6} (v := m.target (I.x 7)) (collect5 1 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2416 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,4,6,7} (v := m.target (I.x 7)) (collect5 1 3 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2417 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,5,6,7} (v := m.target (I.x 7)) (collect5 1 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2418 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,4,5,6,7} (v := m.target (I.x 7)) (collect5 1 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2419 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,4,5,6} (v := m.target (I.x 7)) (collect5 2 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c2420 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,4,5,7} (v := m.target (I.x 7)) (collect5 2 3 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c2421 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,4,6,7} (v := m.target (I.x 7)) (collect5 2 3 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2422 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,5,6,7} (v := m.target (I.x 7)) (collect5 2 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2423 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,4,5,6,7} (v := m.target (I.x 7)) (collect5 2 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2424 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {3,4,5,6,7} (v := m.target (I.x 7)) (collect5 3 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c2425 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 7 0 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c2426 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 7 1 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
  }
theorem rules20 {c} {m : EightWindow c} (I : EightIndex m) : Input20 (value I) := by
  classical
  exact {
    c2427 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 7 2 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c2428 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 7 3 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c2429 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 0 0 (by decide) h0 h1))
    c2430 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 0 1 (by decide) h0 h1))
    c2436 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 7 0 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2439 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 0 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2443 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 0 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2447 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 0 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2449 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 0 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2451 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 0 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2453 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 0 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2460 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 0 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2461 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 0 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2463 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 0 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2466 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 1 1 (by decide) h0 h1))
    c2467 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 1 2 (by decide) h0 h1))
    c2468 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 1 3 (by decide) h0 h1))
    c2475 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2477 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2479 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2481 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2483 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2485 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2487 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2489 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2490 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 7 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2491 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2495 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2497 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2498 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2499 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 1 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2500 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 1 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2502 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 2 1 (by decide) h0 h1))
    c2503 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 2 2 (by decide) h0 h1))
    c2504 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 2 3 (by decide) h0 h1))
    c2509 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2511 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2515 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 2 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2517 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2518 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 7 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2519 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2521 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2522 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 7 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2523 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2525 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2526 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 7 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2527 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2528 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 7 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2532 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 2 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2533 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 2 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2534 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 2 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2535 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 2 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2536 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 2 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2538 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 3 1 (by decide) h0 h1))
    c2539 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 3 2 (by decide) h0 h1))
    c2540 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 3 3 (by decide) h0 h1))
    c2549 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 3 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2554 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 7 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2555 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 3 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2557 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2558 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 7 3 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2561 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2562 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 7 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2563 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2564 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 7 3 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2567 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 3 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2569 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 3 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2570 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 3 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2571 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 3 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c2572 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 7 3 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c2574 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 4 1 (by decide) h0 h1))
    c2575 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 4 2 (by decide) h0 h1))
    c2576 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 7 4 3 (by decide) h0 h1))
    c2583 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2587 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2588 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 7 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c2589 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c2590 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 7 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c2591 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 7 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c2593 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 7 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
  }

end Cached8101.OS8Trace
