import PEqualNP.Research.L_meta_8101.L_meta_8101_EightInput
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightModel
namespace Cached8101.EightSquare
set_option linter.unusedVariables false
def value (m : Model) (pick : Bool → Fin 4 → Fin 4) : Nat → Prop
  | 1 => m.edge 0 0
  | 2 => m.edge 0 1
  | 3 => m.edge 1 0
  | 4 => m.edge 1 1
  | 5 => m.edge 0 2
  | 6 => m.edge 1 2
  | 7 => m.edge 0 3
  | 8 => m.edge 1 3
  | 9 => m.edge 0 4
  | 10 => m.edge 1 4
  | 11 => m.edge 0 5
  | 12 => m.edge 1 5
  | 13 => m.edge 0 6
  | 14 => m.edge 1 6
  | 15 => m.edge 0 7
  | 16 => m.edge 1 7
  | 17 => m.edge 2 0
  | 18 => m.edge 2 1
  | 19 => m.edge 2 2
  | 20 => m.edge 2 3
  | 21 => m.edge 2 4
  | 22 => m.edge 2 5
  | 23 => m.edge 2 6
  | 24 => m.edge 2 7
  | 25 => m.edge 3 0
  | 26 => m.edge 3 1
  | 27 => m.edge 3 2
  | 28 => m.edge 3 3
  | 29 => m.edge 3 4
  | 30 => m.edge 3 5
  | 31 => m.edge 3 6
  | 32 => m.edge 3 7
  | 33 => m.edge 4 0
  | 34 => m.edge 4 1
  | 35 => m.edge 4 2
  | 36 => m.edge 4 3
  | 37 => m.edge 4 4
  | 38 => m.edge 4 5
  | 39 => m.edge 4 6
  | 40 => m.edge 4 7
  | 41 => m.edge 5 0
  | 42 => m.edge 5 1
  | 43 => m.edge 5 2
  | 44 => m.edge 5 3
  | 45 => m.edge 5 4
  | 46 => m.edge 5 5
  | 47 => m.edge 5 6
  | 48 => m.edge 5 7
  | 49 => m.edge 6 0
  | 50 => m.edge 6 1
  | 51 => m.edge 6 2
  | 52 => m.edge 6 3
  | 53 => m.edge 6 4
  | 54 => m.edge 6 5
  | 55 => m.edge 6 6
  | 56 => m.edge 6 7
  | 57 => m.edge 7 0
  | 58 => m.edge 7 1
  | 59 => m.edge 7 2
  | 60 => m.edge 7 3
  | 61 => m.edge 7 4
  | 62 => m.edge 7 5
  | 63 => m.edge 7 6
  | 64 => m.edge 7 7
  | 65 => m.client false 0 0
  | 66 => m.client false 0 1
  | 67 => m.client false 0 2
  | 68 => m.client false 0 3
  | 69 => m.client false 1 0
  | 70 => m.client false 1 1
  | 71 => m.client false 1 2
  | 72 => m.client false 1 3
  | 73 => m.client false 2 0
  | 74 => m.client false 2 1
  | 75 => m.client false 2 2
  | 76 => m.client false 2 3
  | 77 => m.client false 3 0
  | 78 => m.client false 3 1
  | 79 => m.client false 3 2
  | 80 => m.client false 3 3
  | 81 => m.client false 4 0
  | 82 => m.client false 4 1
  | 83 => m.client false 4 2
  | 84 => m.client false 4 3
  | 85 => m.client false 5 0
  | 86 => m.client false 5 1
  | 87 => m.client false 5 2
  | 88 => m.client false 5 3
  | 89 => m.client false 6 0
  | 90 => m.client false 6 1
  | 91 => m.client false 6 2
  | 92 => m.client false 6 3
  | 93 => m.client false 7 0
  | 94 => m.client false 7 1
  | 95 => m.client false 7 2
  | 96 => m.client false 7 3
  | 97 => pick false 0 = 0
  | 98 => pick false 0 = 1
  | 99 => pick false 0 = 2
  | 100 => pick false 0 = 3
  | 101 => pick false 1 = 0
  | 102 => pick false 1 = 1
  | 103 => pick false 1 = 2
  | 104 => pick false 1 = 3
  | 105 => pick false 2 = 0
  | 106 => pick false 2 = 1
  | 107 => pick false 2 = 2
  | 108 => pick false 2 = 3
  | 109 => pick false 3 = 0
  | 110 => pick false 3 = 1
  | 111 => pick false 3 = 2
  | 112 => pick false 3 = 3
  | 113 => good m false 4 0 0
  | 114 => good m false 4 0 1
  | 115 => good m false 4 0 2
  | 116 => good m false 4 0 3
  | 117 => m.client true 0 0
  | 118 => good m false 4 1 0
  | 119 => good m false 4 1 1
  | 120 => good m false 4 1 2
  | 121 => good m false 4 1 3
  | 122 => m.client true 1 0
  | 123 => good m false 4 2 0
  | 124 => good m false 4 2 1
  | 125 => good m false 4 2 2
  | 126 => good m false 4 2 3
  | 127 => m.client true 2 0
  | 128 => good m false 4 3 0
  | 129 => good m false 4 3 1
  | 130 => good m false 4 3 2
  | 131 => good m false 4 3 3
  | 132 => m.client true 3 0
  | 133 => good m false 4 4 1
  | 134 => good m false 4 4 2
  | 135 => good m false 4 4 3
  | 136 => m.client true 4 0
  | 137 => good m false 4 5 0
  | 138 => good m false 4 5 2
  | 139 => good m false 4 5 3
  | 140 => m.client true 5 0
  | 141 => good m false 4 6 0
  | 142 => good m false 4 6 1
  | 143 => good m false 4 6 3
  | 144 => m.client true 6 0
  | 145 => good m false 4 7 0
  | 146 => good m false 4 7 1
  | 147 => good m false 4 7 2
  | 148 => m.client true 7 0
  | 149 => good m false 5 0 0
  | 150 => good m false 5 0 1
  | 151 => good m false 5 0 2
  | 152 => good m false 5 0 3
  | 153 => m.client true 0 1
  | 154 => good m false 5 1 0
  | 155 => good m false 5 1 1
  | 156 => good m false 5 1 2
  | 157 => good m false 5 1 3
  | 158 => m.client true 1 1
  | 159 => good m false 5 2 0
  | 160 => good m false 5 2 1
  | 161 => good m false 5 2 2
  | 162 => good m false 5 2 3
  | 163 => m.client true 2 1
  | 164 => good m false 5 3 0
  | 165 => good m false 5 3 1
  | 166 => good m false 5 3 2
  | 167 => good m false 5 3 3
  | 168 => m.client true 3 1
  | 169 => good m false 5 4 1
  | 170 => good m false 5 4 2
  | 171 => good m false 5 4 3
  | 172 => m.client true 4 1
  | 173 => good m false 5 5 0
  | 174 => good m false 5 5 2
  | 175 => good m false 5 5 3
  | 176 => m.client true 5 1
  | 177 => good m false 5 6 0
  | 178 => good m false 5 6 1
  | 179 => good m false 5 6 3
  | 180 => m.client true 6 1
  | 181 => good m false 5 7 0
  | 182 => good m false 5 7 1
  | 183 => good m false 5 7 2
  | 184 => m.client true 7 1
  | 185 => good m false 6 0 0
  | 186 => good m false 6 0 1
  | 187 => good m false 6 0 2
  | 188 => good m false 6 0 3
  | 189 => m.client true 0 2
  | 190 => good m false 6 1 0
  | 191 => good m false 6 1 1
  | 192 => good m false 6 1 2
  | 193 => good m false 6 1 3
  | 194 => m.client true 1 2
  | 195 => good m false 6 2 0
  | 196 => good m false 6 2 1
  | 197 => good m false 6 2 2
  | 198 => good m false 6 2 3
  | 199 => m.client true 2 2
  | 200 => good m false 6 3 0
  | 201 => good m false 6 3 1
  | 202 => good m false 6 3 2
  | 203 => good m false 6 3 3
  | 204 => m.client true 3 2
  | 205 => good m false 6 4 1
  | 206 => good m false 6 4 2
  | 207 => good m false 6 4 3
  | 208 => m.client true 4 2
  | 209 => good m false 6 5 0
  | 210 => good m false 6 5 2
  | 211 => good m false 6 5 3
  | 212 => m.client true 5 2
  | 213 => good m false 6 6 0
  | 214 => good m false 6 6 1
  | 215 => good m false 6 6 3
  | 216 => m.client true 6 2
  | 217 => good m false 6 7 0
  | 218 => good m false 6 7 1
  | 219 => good m false 6 7 2
  | 220 => m.client true 7 2
  | 221 => good m false 7 0 0
  | 222 => good m false 7 0 1
  | 223 => good m false 7 0 2
  | 224 => good m false 7 0 3
  | 225 => m.client true 0 3
  | 226 => good m false 7 1 0
  | 227 => good m false 7 1 1
  | 228 => good m false 7 1 2
  | 229 => good m false 7 1 3
  | 230 => m.client true 1 3
  | 231 => good m false 7 2 0
  | 232 => good m false 7 2 1
  | 233 => good m false 7 2 2
  | 234 => good m false 7 2 3
  | 235 => m.client true 2 3
  | 236 => good m false 7 3 0
  | 237 => good m false 7 3 1
  | 238 => good m false 7 3 2
  | 239 => good m false 7 3 3
  | 240 => m.client true 3 3
  | 241 => good m false 7 4 1
  | 242 => good m false 7 4 2
  | 243 => good m false 7 4 3
  | 244 => m.client true 4 3
  | 245 => good m false 7 5 0
  | 246 => good m false 7 5 2
  | 247 => good m false 7 5 3
  | 248 => m.client true 5 3
  | 249 => good m false 7 6 0
  | 250 => good m false 7 6 1
  | 251 => good m false 7 6 3
  | 252 => m.client true 6 3
  | 253 => good m false 7 7 0
  | 254 => good m false 7 7 1
  | 255 => good m false 7 7 2
  | 256 => m.client true 7 3
  | 257 => pick true 0 = 0
  | 258 => pick true 0 = 1
  | 259 => pick true 0 = 2
  | 260 => pick true 0 = 3
  | 261 => pick true 1 = 0
  | 262 => pick true 1 = 1
  | 263 => pick true 1 = 2
  | 264 => pick true 1 = 3
  | 265 => pick true 2 = 0
  | 266 => pick true 2 = 1
  | 267 => pick true 2 = 2
  | 268 => pick true 2 = 3
  | 269 => pick true 3 = 0
  | 270 => pick true 3 = 1
  | 271 => pick true 3 = 2
  | 272 => pick true 3 = 3
  | 273 => good m true 4 0 0
  | 274 => good m true 4 0 1
  | 275 => good m true 4 0 2
  | 276 => good m true 4 0 3
  | 277 => good m true 4 1 0
  | 278 => good m true 4 1 1
  | 279 => good m true 4 1 2
  | 280 => good m true 4 1 3
  | 281 => good m true 4 2 0
  | 282 => good m true 4 2 1
  | 283 => good m true 4 2 2
  | 284 => good m true 4 2 3
  | 285 => good m true 4 3 0
  | 286 => good m true 4 3 1
  | 287 => good m true 4 3 2
  | 288 => good m true 4 3 3
  | 289 => good m true 4 4 1
  | 290 => good m true 4 4 2
  | 291 => good m true 4 4 3
  | 292 => good m true 4 5 0
  | 293 => good m true 4 5 2
  | 294 => good m true 4 5 3
  | 295 => good m true 4 6 0
  | 296 => good m true 4 6 1
  | 297 => good m true 4 6 3
  | 298 => good m true 4 7 0
  | 299 => good m true 4 7 1
  | 300 => good m true 4 7 2
  | 301 => good m true 5 0 0
  | 302 => good m true 5 0 1
  | 303 => good m true 5 0 2
  | 304 => good m true 5 0 3
  | 305 => good m true 5 1 0
  | 306 => good m true 5 1 1
  | 307 => good m true 5 1 2
  | 308 => good m true 5 1 3
  | 309 => good m true 5 2 0
  | 310 => good m true 5 2 1
  | 311 => good m true 5 2 2
  | 312 => good m true 5 2 3
  | 313 => good m true 5 3 0
  | 314 => good m true 5 3 1
  | 315 => good m true 5 3 2
  | 316 => good m true 5 3 3
  | 317 => good m true 5 4 1
  | 318 => good m true 5 4 2
  | 319 => good m true 5 4 3
  | 320 => good m true 5 5 0
  | 321 => good m true 5 5 2
  | 322 => good m true 5 5 3
  | 323 => good m true 5 6 0
  | 324 => good m true 5 6 1
  | 325 => good m true 5 6 3
  | 326 => good m true 5 7 0
  | 327 => good m true 5 7 1
  | 328 => good m true 5 7 2
  | 329 => good m true 6 0 0
  | 330 => good m true 6 0 1
  | 331 => good m true 6 0 2
  | 332 => good m true 6 0 3
  | 333 => good m true 6 1 0
  | 334 => good m true 6 1 1
  | 335 => good m true 6 1 2
  | 336 => good m true 6 1 3
  | 337 => good m true 6 2 0
  | 338 => good m true 6 2 1
  | 339 => good m true 6 2 2
  | 340 => good m true 6 2 3
  | 341 => good m true 6 3 0
  | 342 => good m true 6 3 1
  | 343 => good m true 6 3 2
  | 344 => good m true 6 3 3
  | 345 => good m true 6 4 1
  | 346 => good m true 6 4 2
  | 347 => good m true 6 4 3
  | 348 => good m true 6 5 0
  | 349 => good m true 6 5 2
  | 350 => good m true 6 5 3
  | 351 => good m true 6 6 0
  | 352 => good m true 6 6 1
  | 353 => good m true 6 6 3
  | 354 => good m true 6 7 0
  | 355 => good m true 6 7 1
  | 356 => good m true 6 7 2
  | 357 => good m true 7 0 0
  | 358 => good m true 7 0 1
  | 359 => good m true 7 0 2
  | 360 => good m true 7 0 3
  | 361 => good m true 7 1 0
  | 362 => good m true 7 1 1
  | 363 => good m true 7 1 2
  | 364 => good m true 7 1 3
  | 365 => good m true 7 2 0
  | 366 => good m true 7 2 1
  | 367 => good m true 7 2 2
  | 368 => good m true 7 2 3
  | 369 => good m true 7 3 0
  | 370 => good m true 7 3 1
  | 371 => good m true 7 3 2
  | 372 => good m true 7 3 3
  | 373 => good m true 7 4 1
  | 374 => good m true 7 4 2
  | 375 => good m true 7 4 3
  | 376 => good m true 7 5 0
  | 377 => good m true 7 5 2
  | 378 => good m true 7 5 3
  | 379 => good m true 7 6 0
  | 380 => good m true 7 6 1
  | 381 => good m true 7 6 3
  | 382 => good m true 7 7 0
  | 383 => good m true 7 7 1
  | 384 => good m true 7 7 2
  | _ => False
theorem goodAt {m : Model} {pick : Bool → Fin 4 → Fin 4} (h : Ordered m pick) {d a r}
    (ha : pick d a = r) : good m d (tag a) (tag a) r := ha ▸ h.chosen d a
end Cached8101.EightSquare
