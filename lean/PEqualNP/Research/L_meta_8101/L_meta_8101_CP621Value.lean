import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairOrdering
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP621TraceInput
namespace Cached8101.CP621Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
def value {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,2,1⟩ : Shape)) (n : Nat) : Prop := match n with
  | 1 => edge J.toIndex 0 0
  | 2 => edge J.toIndex 0 1
  | 3 => edge J.toIndex 1 0
  | 4 => edge J.toIndex 1 1
  | 5 => edge J.toIndex 0 2
  | 6 => edge J.toIndex 1 2
  | 7 => edge J.toIndex 0 3
  | 8 => edge J.toIndex 1 3
  | 9 => edge J.toIndex 0 4
  | 10 => edge J.toIndex 1 4
  | 11 => edge J.toIndex 0 5
  | 12 => edge J.toIndex 1 5
  | 13 => edge J.toIndex 0 6
  | 14 => edge J.toIndex 1 6
  | 15 => edge J.toIndex 2 0
  | 16 => edge J.toIndex 2 1
  | 17 => edge J.toIndex 2 2
  | 18 => edge J.toIndex 2 3
  | 19 => edge J.toIndex 2 4
  | 20 => edge J.toIndex 2 5
  | 21 => edge J.toIndex 2 6
  | 22 => edge J.toIndex 3 0
  | 23 => edge J.toIndex 3 1
  | 24 => edge J.toIndex 3 2
  | 25 => edge J.toIndex 3 3
  | 26 => edge J.toIndex 3 4
  | 27 => edge J.toIndex 3 5
  | 28 => edge J.toIndex 3 6
  | 29 => edge J.toIndex 4 0
  | 30 => edge J.toIndex 4 1
  | 31 => edge J.toIndex 4 2
  | 32 => edge J.toIndex 4 3
  | 33 => edge J.toIndex 4 4
  | 34 => edge J.toIndex 4 5
  | 35 => edge J.toIndex 4 6
  | 36 => edge J.toIndex 5 0
  | 37 => edge J.toIndex 5 1
  | 38 => edge J.toIndex 5 2
  | 39 => edge J.toIndex 5 3
  | 40 => edge J.toIndex 5 4
  | 41 => edge J.toIndex 5 5
  | 42 => edge J.toIndex 5 6
  | 43 => edge J.toIndex 6 0
  | 44 => edge J.toIndex 6 1
  | 45 => edge J.toIndex 6 2
  | 46 => edge J.toIndex 6 3
  | 47 => edge J.toIndex 6 4
  | 48 => edge J.toIndex 6 5
  | 49 => edge J.toIndex 6 6
  | 50 => edge J.toIndex 7 0
  | 51 => edge J.toIndex 7 1
  | 52 => edge J.toIndex 7 2
  | 53 => edge J.toIndex 7 3
  | 54 => edge J.toIndex 7 4
  | 55 => edge J.toIndex 7 5
  | 56 => edge J.toIndex 7 6
  | 57 => g J.toIndex false 0 4
  | 58 => g J.toIndex false 1 4
  | 59 => g J.toIndex false 2 4
  | 60 => g J.toIndex false 3 4
  | 61 => g J.toIndex false 4 4
  | 62 => g J.toIndex false 5 4
  | 63 => g J.toIndex false 6 4
  | 64 => g J.toIndex false 7 4
  | 65 => g J.toIndex false 0 5
  | 66 => g J.toIndex false 1 5
  | 67 => g J.toIndex false 2 5
  | 68 => g J.toIndex false 3 5
  | 69 => g J.toIndex false 4 5
  | 70 => g J.toIndex false 5 5
  | 71 => g J.toIndex false 6 5
  | 72 => g J.toIndex false 7 5
  | 73 => g J.toIndex false 0 1
  | 74 => J.r false 0 = 0
  | 75 => J.r false 0 = 1
  | 76 => J.r false 0 = 2
  | 77 => J.r false 0 = 3
  | 78 => J.r false 0 = 6
  | 79 => g J.toIndex false 0 0
  | 80 => g J.toIndex false 0 2
  | 81 => g J.toIndex false 0 3
  | 82 => g J.toIndex false 0 6
  | 83 => ph J.toIndex false 0 0
  | 84 => ph J.toIndex false 0 1
  | 85 => ph J.toIndex false 0 2
  | 86 => ph J.toIndex false 0 3
  | 87 => pure J.toIndex false 0
  | 88 => pure J.toIndex false 1
  | 89 => pure J.toIndex false 2
  | 90 => pure J.toIndex false 3
  | 91 => g J.toIndex true 0 0
  | 92 => g J.toIndex false 1 0
  | 93 => g J.toIndex false 2 0
  | 94 => g J.toIndex false 3 0
  | 95 => g J.toIndex false 4 0
  | 96 => g J.toIndex false 5 0
  | 97 => g J.toIndex false 6 0
  | 98 => g J.toIndex false 7 0
  | 99 => g J.toIndex true 0 1
  | 100 => g J.toIndex false 1 1
  | 101 => g J.toIndex false 2 1
  | 102 => g J.toIndex false 3 1
  | 103 => g J.toIndex false 4 1
  | 104 => g J.toIndex false 5 1
  | 105 => g J.toIndex false 6 1
  | 106 => g J.toIndex false 7 1
  | 107 => g J.toIndex true 0 2
  | 108 => g J.toIndex false 1 2
  | 109 => g J.toIndex false 2 2
  | 110 => g J.toIndex false 3 2
  | 111 => g J.toIndex false 4 2
  | 112 => g J.toIndex false 5 2
  | 113 => g J.toIndex false 6 2
  | 114 => g J.toIndex false 7 2
  | 115 => g J.toIndex true 0 3
  | 116 => g J.toIndex false 1 3
  | 117 => g J.toIndex false 2 3
  | 118 => g J.toIndex false 3 3
  | 119 => g J.toIndex false 4 3
  | 120 => g J.toIndex false 5 3
  | 121 => g J.toIndex false 6 3
  | 122 => g J.toIndex false 7 3
  | 123 => g J.toIndex true 0 6
  | 124 => g J.toIndex false 1 6
  | 125 => g J.toIndex false 2 6
  | 126 => g J.toIndex false 3 6
  | 127 => g J.toIndex false 4 6
  | 128 => g J.toIndex false 5 6
  | 129 => g J.toIndex false 6 6
  | 130 => g J.toIndex false 7 6
  | 131 => omitAt J.toIndex false 0 1 0
  | 132 => g J.toIndex true 1 0
  | 133 => g J.toIndex true 2 0
  | 134 => g J.toIndex true 3 0
  | 135 => g J.toIndex true 4 0
  | 136 => g J.toIndex true 5 0
  | 137 => g J.toIndex true 6 0
  | 138 => omitAt J.toIndex false 0 1 1
  | 139 => g J.toIndex true 1 1
  | 140 => g J.toIndex true 2 1
  | 141 => g J.toIndex true 3 1
  | 142 => g J.toIndex true 4 1
  | 143 => g J.toIndex true 5 1
  | 144 => g J.toIndex true 6 1
  | 145 => omitAt J.toIndex false 0 1 2
  | 146 => g J.toIndex true 1 2
  | 147 => g J.toIndex true 2 2
  | 148 => g J.toIndex true 3 2
  | 149 => g J.toIndex true 4 2
  | 150 => g J.toIndex true 5 2
  | 151 => g J.toIndex true 6 2
  | 152 => omitAt J.toIndex false 0 1 3
  | 153 => g J.toIndex true 1 3
  | 154 => g J.toIndex true 2 3
  | 155 => g J.toIndex true 3 3
  | 156 => g J.toIndex true 4 3
  | 157 => g J.toIndex true 5 3
  | 158 => g J.toIndex true 6 3
  | 159 => omitAt J.toIndex false 0 1 6
  | 160 => g J.toIndex true 1 6
  | 161 => g J.toIndex true 2 6
  | 162 => g J.toIndex true 3 6
  | 163 => g J.toIndex true 4 6
  | 164 => g J.toIndex true 5 6
  | 165 => g J.toIndex true 6 6
  | 166 => omitAt J.toIndex false 0 2 0
  | 167 => omitAt J.toIndex false 0 2 1
  | 168 => omitAt J.toIndex false 0 2 2
  | 169 => omitAt J.toIndex false 0 2 3
  | 170 => omitAt J.toIndex false 0 2 6
  | 171 => omitAt J.toIndex false 0 3 0
  | 172 => omitAt J.toIndex false 0 3 1
  | 173 => omitAt J.toIndex false 0 3 2
  | 174 => omitAt J.toIndex false 0 3 3
  | 175 => omitAt J.toIndex false 0 3 6
  | 176 => omitAt J.toIndex false 0 4 0
  | 177 => omitAt J.toIndex false 0 4 1
  | 178 => omitAt J.toIndex false 0 4 2
  | 179 => omitAt J.toIndex false 0 4 3
  | 180 => omitAt J.toIndex false 0 4 6
  | 181 => omitAt J.toIndex false 0 5 0
  | 182 => omitAt J.toIndex false 0 5 1
  | 183 => omitAt J.toIndex false 0 5 2
  | 184 => omitAt J.toIndex false 0 5 3
  | 185 => omitAt J.toIndex false 0 5 6
  | 186 => omitAt J.toIndex false 0 6 0
  | 187 => omitAt J.toIndex false 0 6 1
  | 188 => omitAt J.toIndex false 0 6 2
  | 189 => omitAt J.toIndex false 0 6 3
  | 190 => omitAt J.toIndex false 0 6 6
  | 191 => omitAt J.toIndex false 0 7 0
  | 192 => omitAt J.toIndex false 0 7 1
  | 193 => omitAt J.toIndex false 0 7 2
  | 194 => omitAt J.toIndex false 0 7 3
  | 195 => omitAt J.toIndex false 0 7 6
  | 196 => J.r false 1 = 0
  | 197 => J.r false 1 = 1
  | 198 => J.r false 1 = 2
  | 199 => J.r false 1 = 3
  | 200 => J.r false 1 = 6
  | 201 => ph J.toIndex false 1 0
  | 202 => ph J.toIndex false 1 1
  | 203 => ph J.toIndex false 1 2
  | 204 => ph J.toIndex false 1 3
  | 205 => omitAt J.toIndex false 1 0 0
  | 206 => omitAt J.toIndex false 1 0 1
  | 207 => omitAt J.toIndex false 1 0 2
  | 208 => omitAt J.toIndex false 1 0 3
  | 209 => omitAt J.toIndex false 1 0 6
  | 210 => omitAt J.toIndex false 1 2 0
  | 211 => omitAt J.toIndex false 1 2 1
  | 212 => omitAt J.toIndex false 1 2 2
  | 213 => omitAt J.toIndex false 1 2 3
  | 214 => omitAt J.toIndex false 1 2 6
  | 215 => omitAt J.toIndex false 1 3 0
  | 216 => omitAt J.toIndex false 1 3 1
  | 217 => omitAt J.toIndex false 1 3 2
  | 218 => omitAt J.toIndex false 1 3 3
  | 219 => omitAt J.toIndex false 1 3 6
  | 220 => omitAt J.toIndex false 1 4 0
  | 221 => omitAt J.toIndex false 1 4 1
  | 222 => omitAt J.toIndex false 1 4 2
  | 223 => omitAt J.toIndex false 1 4 3
  | 224 => omitAt J.toIndex false 1 4 6
  | 225 => omitAt J.toIndex false 1 5 0
  | 226 => omitAt J.toIndex false 1 5 1
  | 227 => omitAt J.toIndex false 1 5 2
  | 228 => omitAt J.toIndex false 1 5 3
  | 229 => omitAt J.toIndex false 1 5 6
  | 230 => omitAt J.toIndex false 1 6 0
  | 231 => omitAt J.toIndex false 1 6 1
  | 232 => omitAt J.toIndex false 1 6 2
  | 233 => omitAt J.toIndex false 1 6 3
  | 234 => omitAt J.toIndex false 1 6 6
  | 235 => omitAt J.toIndex false 1 7 0
  | 236 => omitAt J.toIndex false 1 7 1
  | 237 => omitAt J.toIndex false 1 7 2
  | 238 => omitAt J.toIndex false 1 7 3
  | 239 => omitAt J.toIndex false 1 7 6
  | 240 => J.r false 2 = 0
  | 241 => J.r false 2 = 1
  | 242 => J.r false 2 = 2
  | 243 => J.r false 2 = 3
  | 244 => J.r false 2 = 6
  | 245 => ph J.toIndex false 2 0
  | 246 => ph J.toIndex false 2 1
  | 247 => ph J.toIndex false 2 2
  | 248 => ph J.toIndex false 2 3
  | 249 => omitAt J.toIndex false 2 0 0
  | 250 => omitAt J.toIndex false 2 0 1
  | 251 => omitAt J.toIndex false 2 0 2
  | 252 => omitAt J.toIndex false 2 0 3
  | 253 => omitAt J.toIndex false 2 0 6
  | 254 => omitAt J.toIndex false 2 1 0
  | 255 => omitAt J.toIndex false 2 1 1
  | 256 => omitAt J.toIndex false 2 1 2
  | 257 => omitAt J.toIndex false 2 1 3
  | 258 => omitAt J.toIndex false 2 1 6
  | 259 => omitAt J.toIndex false 2 3 0
  | 260 => omitAt J.toIndex false 2 3 1
  | 261 => omitAt J.toIndex false 2 3 2
  | 262 => omitAt J.toIndex false 2 3 3
  | 263 => omitAt J.toIndex false 2 3 6
  | 264 => omitAt J.toIndex false 2 4 0
  | 265 => omitAt J.toIndex false 2 4 1
  | 266 => omitAt J.toIndex false 2 4 2
  | 267 => omitAt J.toIndex false 2 4 3
  | 268 => omitAt J.toIndex false 2 4 6
  | 269 => omitAt J.toIndex false 2 5 0
  | 270 => omitAt J.toIndex false 2 5 1
  | 271 => omitAt J.toIndex false 2 5 2
  | 272 => omitAt J.toIndex false 2 5 3
  | 273 => omitAt J.toIndex false 2 5 6
  | 274 => omitAt J.toIndex false 2 6 0
  | 275 => omitAt J.toIndex false 2 6 1
  | 276 => omitAt J.toIndex false 2 6 2
  | 277 => omitAt J.toIndex false 2 6 3
  | 278 => omitAt J.toIndex false 2 6 6
  | 279 => omitAt J.toIndex false 2 7 0
  | 280 => omitAt J.toIndex false 2 7 1
  | 281 => omitAt J.toIndex false 2 7 2
  | 282 => omitAt J.toIndex false 2 7 3
  | 283 => omitAt J.toIndex false 2 7 6
  | 284 => J.r false 3 = 0
  | 285 => J.r false 3 = 1
  | 286 => J.r false 3 = 2
  | 287 => J.r false 3 = 3
  | 288 => J.r false 3 = 6
  | 289 => ph J.toIndex false 3 0
  | 290 => ph J.toIndex false 3 1
  | 291 => ph J.toIndex false 3 2
  | 292 => ph J.toIndex false 3 3
  | 293 => omitAt J.toIndex false 3 0 0
  | 294 => omitAt J.toIndex false 3 0 1
  | 295 => omitAt J.toIndex false 3 0 2
  | 296 => omitAt J.toIndex false 3 0 3
  | 297 => omitAt J.toIndex false 3 0 6
  | 298 => omitAt J.toIndex false 3 1 0
  | 299 => omitAt J.toIndex false 3 1 1
  | 300 => omitAt J.toIndex false 3 1 2
  | 301 => omitAt J.toIndex false 3 1 3
  | 302 => omitAt J.toIndex false 3 1 6
  | 303 => omitAt J.toIndex false 3 2 0
  | 304 => omitAt J.toIndex false 3 2 1
  | 305 => omitAt J.toIndex false 3 2 2
  | 306 => omitAt J.toIndex false 3 2 3
  | 307 => omitAt J.toIndex false 3 2 6
  | 308 => omitAt J.toIndex false 3 4 0
  | 309 => omitAt J.toIndex false 3 4 1
  | 310 => omitAt J.toIndex false 3 4 2
  | 311 => omitAt J.toIndex false 3 4 3
  | 312 => omitAt J.toIndex false 3 4 6
  | 313 => omitAt J.toIndex false 3 5 0
  | 314 => omitAt J.toIndex false 3 5 1
  | 315 => omitAt J.toIndex false 3 5 2
  | 316 => omitAt J.toIndex false 3 5 3
  | 317 => omitAt J.toIndex false 3 5 6
  | 318 => omitAt J.toIndex false 3 6 0
  | 319 => omitAt J.toIndex false 3 6 1
  | 320 => omitAt J.toIndex false 3 6 2
  | 321 => omitAt J.toIndex false 3 6 3
  | 322 => omitAt J.toIndex false 3 6 6
  | 323 => omitAt J.toIndex false 3 7 0
  | 324 => omitAt J.toIndex false 3 7 1
  | 325 => omitAt J.toIndex false 3 7 2
  | 326 => omitAt J.toIndex false 3 7 3
  | 327 => omitAt J.toIndex false 3 7 6
  | 328 => J.r false 4 = 0
  | 329 => J.r false 4 = 1
  | 330 => J.r false 4 = 2
  | 331 => J.r false 4 = 3
  | 332 => J.r false 4 = 6
  | 333 => ph J.toIndex false 4 0
  | 334 => ph J.toIndex false 4 1
  | 335 => ph J.toIndex false 4 2
  | 336 => ph J.toIndex false 4 3
  | 337 => omitAt J.toIndex false 4 0 0
  | 338 => omitAt J.toIndex false 4 0 1
  | 339 => omitAt J.toIndex false 4 0 2
  | 340 => omitAt J.toIndex false 4 0 3
  | 341 => omitAt J.toIndex false 4 0 6
  | 342 => omitAt J.toIndex false 4 1 0
  | 343 => omitAt J.toIndex false 4 1 1
  | 344 => omitAt J.toIndex false 4 1 2
  | 345 => omitAt J.toIndex false 4 1 3
  | 346 => omitAt J.toIndex false 4 1 6
  | 347 => omitAt J.toIndex false 4 2 0
  | 348 => omitAt J.toIndex false 4 2 1
  | 349 => omitAt J.toIndex false 4 2 2
  | 350 => omitAt J.toIndex false 4 2 3
  | 351 => omitAt J.toIndex false 4 2 6
  | 352 => omitAt J.toIndex false 4 3 0
  | 353 => omitAt J.toIndex false 4 3 1
  | 354 => omitAt J.toIndex false 4 3 2
  | 355 => omitAt J.toIndex false 4 3 3
  | 356 => omitAt J.toIndex false 4 3 6
  | 357 => omitAt J.toIndex false 4 5 0
  | 358 => omitAt J.toIndex false 4 5 1
  | 359 => omitAt J.toIndex false 4 5 2
  | 360 => omitAt J.toIndex false 4 5 3
  | 361 => omitAt J.toIndex false 4 5 6
  | 362 => omitAt J.toIndex false 4 6 0
  | 363 => omitAt J.toIndex false 4 6 1
  | 364 => omitAt J.toIndex false 4 6 2
  | 365 => omitAt J.toIndex false 4 6 3
  | 366 => omitAt J.toIndex false 4 6 6
  | 367 => omitAt J.toIndex false 4 7 0
  | 368 => omitAt J.toIndex false 4 7 1
  | 369 => omitAt J.toIndex false 4 7 2
  | 370 => omitAt J.toIndex false 4 7 3
  | 371 => omitAt J.toIndex false 4 7 6
  | 372 => J.r false 5 = 0
  | 373 => J.r false 5 = 1
  | 374 => J.r false 5 = 2
  | 375 => J.r false 5 = 3
  | 376 => J.r false 5 = 6
  | 377 => ph J.toIndex false 5 0
  | 378 => ph J.toIndex false 5 1
  | 379 => ph J.toIndex false 5 2
  | 380 => ph J.toIndex false 5 3
  | 381 => omitAt J.toIndex false 5 0 0
  | 382 => omitAt J.toIndex false 5 0 1
  | 383 => omitAt J.toIndex false 5 0 2
  | 384 => omitAt J.toIndex false 5 0 3
  | 385 => omitAt J.toIndex false 5 0 6
  | 386 => omitAt J.toIndex false 5 1 0
  | 387 => omitAt J.toIndex false 5 1 1
  | 388 => omitAt J.toIndex false 5 1 2
  | 389 => omitAt J.toIndex false 5 1 3
  | 390 => omitAt J.toIndex false 5 1 6
  | 391 => omitAt J.toIndex false 5 2 0
  | 392 => omitAt J.toIndex false 5 2 1
  | 393 => omitAt J.toIndex false 5 2 2
  | 394 => omitAt J.toIndex false 5 2 3
  | 395 => omitAt J.toIndex false 5 2 6
  | 396 => omitAt J.toIndex false 5 3 0
  | 397 => omitAt J.toIndex false 5 3 1
  | 398 => omitAt J.toIndex false 5 3 2
  | 399 => omitAt J.toIndex false 5 3 3
  | 400 => omitAt J.toIndex false 5 3 6
  | 401 => omitAt J.toIndex false 5 4 0
  | 402 => omitAt J.toIndex false 5 4 1
  | 403 => omitAt J.toIndex false 5 4 2
  | 404 => omitAt J.toIndex false 5 4 3
  | 405 => omitAt J.toIndex false 5 4 6
  | 406 => omitAt J.toIndex false 5 6 0
  | 407 => omitAt J.toIndex false 5 6 1
  | 408 => omitAt J.toIndex false 5 6 2
  | 409 => omitAt J.toIndex false 5 6 3
  | 410 => omitAt J.toIndex false 5 6 6
  | 411 => omitAt J.toIndex false 5 7 0
  | 412 => omitAt J.toIndex false 5 7 1
  | 413 => omitAt J.toIndex false 5 7 2
  | 414 => omitAt J.toIndex false 5 7 3
  | 415 => omitAt J.toIndex false 5 7 6
  | 416 => J.r false 6 = 0
  | 417 => J.r false 6 = 1
  | 418 => J.r false 6 = 2
  | 419 => J.r false 6 = 3
  | 420 => J.r false 6 = 6
  | 421 => ph J.toIndex false 6 0
  | 422 => ph J.toIndex false 6 1
  | 423 => ph J.toIndex false 6 2
  | 424 => ph J.toIndex false 6 3
  | 430 => g J.toIndex true 0 4
  | 436 => g J.toIndex true 1 4
  | 442 => g J.toIndex true 2 4
  | 448 => g J.toIndex true 3 4
  | 454 => g J.toIndex true 4 4
  | 460 => g J.toIndex true 5 4
  | 466 => g J.toIndex true 6 4
  | 467 => own J.toIndex false 6 0
  | 468 => omitAt J.toIndex false 6 0 0
  | 469 => omitAt J.toIndex false 6 0 1
  | 470 => omitAt J.toIndex false 6 0 2
  | 471 => omitAt J.toIndex false 6 0 3
  | 472 => omitAt J.toIndex false 6 0 6
  | 473 => own J.toIndex false 6 1
  | 474 => omitAt J.toIndex false 6 1 0
  | 475 => omitAt J.toIndex false 6 1 1
  | 476 => omitAt J.toIndex false 6 1 2
  | 477 => omitAt J.toIndex false 6 1 3
  | 478 => omitAt J.toIndex false 6 1 6
  | 479 => own J.toIndex false 6 2
  | 480 => omitAt J.toIndex false 6 2 0
  | 481 => omitAt J.toIndex false 6 2 1
  | 482 => omitAt J.toIndex false 6 2 2
  | 483 => omitAt J.toIndex false 6 2 3
  | 484 => omitAt J.toIndex false 6 2 6
  | 485 => own J.toIndex false 6 3
  | 486 => omitAt J.toIndex false 6 3 0
  | 487 => omitAt J.toIndex false 6 3 1
  | 488 => omitAt J.toIndex false 6 3 2
  | 489 => omitAt J.toIndex false 6 3 3
  | 490 => omitAt J.toIndex false 6 3 6
  | 491 => own J.toIndex false 6 4
  | 492 => omitAt J.toIndex false 6 4 0
  | 493 => omitAt J.toIndex false 6 4 1
  | 494 => omitAt J.toIndex false 6 4 2
  | 495 => omitAt J.toIndex false 6 4 3
  | 496 => omitAt J.toIndex false 6 4 6
  | 497 => own J.toIndex false 6 5
  | 498 => omitAt J.toIndex false 6 5 0
  | 499 => omitAt J.toIndex false 6 5 1
  | 500 => omitAt J.toIndex false 6 5 2
  | 501 => omitAt J.toIndex false 6 5 3
  | 502 => omitAt J.toIndex false 6 5 6
  | 503 => own J.toIndex false 6 7
  | 504 => omitAt J.toIndex false 6 7 0
  | 505 => omitAt J.toIndex false 6 7 1
  | 506 => omitAt J.toIndex false 6 7 2
  | 507 => omitAt J.toIndex false 6 7 3
  | 508 => omitAt J.toIndex false 6 7 6
  | 509 => J.r false 7 = 0
  | 510 => J.r false 7 = 1
  | 511 => J.r false 7 = 2
  | 512 => J.r false 7 = 3
  | 513 => J.r false 7 = 6
  | 514 => ph J.toIndex false 7 0
  | 515 => ph J.toIndex false 7 1
  | 516 => ph J.toIndex false 7 2
  | 517 => ph J.toIndex false 7 3
  | 523 => g J.toIndex true 0 5
  | 529 => g J.toIndex true 1 5
  | 535 => g J.toIndex true 2 5
  | 541 => g J.toIndex true 3 5
  | 547 => g J.toIndex true 4 5
  | 553 => g J.toIndex true 5 5
  | 559 => g J.toIndex true 6 5
  | 560 => own J.toIndex false 7 0
  | 561 => omitAt J.toIndex false 7 0 0
  | 562 => omitAt J.toIndex false 7 0 1
  | 563 => omitAt J.toIndex false 7 0 2
  | 564 => omitAt J.toIndex false 7 0 3
  | 565 => omitAt J.toIndex false 7 0 6
  | 566 => own J.toIndex false 7 1
  | 567 => omitAt J.toIndex false 7 1 0
  | 568 => omitAt J.toIndex false 7 1 1
  | 569 => omitAt J.toIndex false 7 1 2
  | 570 => omitAt J.toIndex false 7 1 3
  | 571 => omitAt J.toIndex false 7 1 6
  | 572 => own J.toIndex false 7 2
  | 573 => omitAt J.toIndex false 7 2 0
  | 574 => omitAt J.toIndex false 7 2 1
  | 575 => omitAt J.toIndex false 7 2 2
  | 576 => omitAt J.toIndex false 7 2 3
  | 577 => omitAt J.toIndex false 7 2 6
  | 578 => own J.toIndex false 7 3
  | 579 => omitAt J.toIndex false 7 3 0
  | 580 => omitAt J.toIndex false 7 3 1
  | 581 => omitAt J.toIndex false 7 3 2
  | 582 => omitAt J.toIndex false 7 3 3
  | 583 => omitAt J.toIndex false 7 3 6
  | 584 => own J.toIndex false 7 4
  | 585 => omitAt J.toIndex false 7 4 0
  | 586 => omitAt J.toIndex false 7 4 1
  | 587 => omitAt J.toIndex false 7 4 2
  | 588 => omitAt J.toIndex false 7 4 3
  | 589 => omitAt J.toIndex false 7 4 6
  | 590 => own J.toIndex false 7 5
  | 591 => omitAt J.toIndex false 7 5 0
  | 592 => omitAt J.toIndex false 7 5 1
  | 593 => omitAt J.toIndex false 7 5 2
  | 594 => omitAt J.toIndex false 7 5 3
  | 595 => omitAt J.toIndex false 7 5 6
  | 596 => own J.toIndex false 7 6
  | 597 => omitAt J.toIndex false 7 6 0
  | 598 => omitAt J.toIndex false 7 6 1
  | 599 => omitAt J.toIndex false 7 6 2
  | 600 => omitAt J.toIndex false 7 6 3
  | 601 => omitAt J.toIndex false 7 6 6
  | 602 => J.r true 0 = 0
  | 603 => J.r true 0 = 1
  | 604 => J.r true 0 = 2
  | 605 => J.r true 0 = 3
  | 606 => J.r true 0 = 4
  | 607 => J.r true 0 = 5
  | 608 => ph J.toIndex true 0 0
  | 609 => ph J.toIndex true 0 1
  | 610 => ph J.toIndex true 0 2
  | 611 => ph J.toIndex true 0 3
  | 612 => pure J.toIndex true 0
  | 613 => pure J.toIndex true 1
  | 614 => pure J.toIndex true 2
  | 615 => pure J.toIndex true 3
  | 616 => omitAt J.toIndex true 0 1 0
  | 617 => omitAt J.toIndex true 0 1 1
  | 618 => omitAt J.toIndex true 0 1 2
  | 619 => omitAt J.toIndex true 0 1 3
  | 620 => omitAt J.toIndex true 0 1 4
  | 621 => omitAt J.toIndex true 0 1 5
  | 622 => omitAt J.toIndex true 0 2 0
  | 623 => omitAt J.toIndex true 0 2 1
  | 624 => omitAt J.toIndex true 0 2 2
  | 625 => omitAt J.toIndex true 0 2 3
  | 626 => omitAt J.toIndex true 0 2 4
  | 627 => omitAt J.toIndex true 0 2 5
  | 628 => omitAt J.toIndex true 0 3 0
  | 629 => omitAt J.toIndex true 0 3 1
  | 630 => omitAt J.toIndex true 0 3 2
  | 631 => omitAt J.toIndex true 0 3 3
  | 632 => omitAt J.toIndex true 0 3 4
  | 633 => omitAt J.toIndex true 0 3 5
  | 634 => omitAt J.toIndex true 0 4 0
  | 635 => omitAt J.toIndex true 0 4 1
  | 636 => omitAt J.toIndex true 0 4 2
  | 637 => omitAt J.toIndex true 0 4 3
  | 638 => omitAt J.toIndex true 0 4 4
  | 639 => omitAt J.toIndex true 0 4 5
  | 640 => omitAt J.toIndex true 0 5 0
  | 641 => omitAt J.toIndex true 0 5 1
  | 642 => omitAt J.toIndex true 0 5 2
  | 643 => omitAt J.toIndex true 0 5 3
  | 644 => omitAt J.toIndex true 0 5 4
  | 645 => omitAt J.toIndex true 0 5 5
  | 646 => omitAt J.toIndex true 0 6 0
  | 647 => omitAt J.toIndex true 0 6 1
  | 648 => omitAt J.toIndex true 0 6 2
  | 649 => omitAt J.toIndex true 0 6 3
  | 650 => omitAt J.toIndex true 0 6 4
  | 651 => omitAt J.toIndex true 0 6 5
  | 652 => J.r true 1 = 0
  | 653 => J.r true 1 = 1
  | 654 => J.r true 1 = 2
  | 655 => J.r true 1 = 3
  | 656 => J.r true 1 = 4
  | 657 => J.r true 1 = 5
  | 658 => ph J.toIndex true 1 0
  | 659 => ph J.toIndex true 1 1
  | 660 => ph J.toIndex true 1 2
  | 661 => ph J.toIndex true 1 3
  | 662 => omitAt J.toIndex true 1 0 0
  | 663 => omitAt J.toIndex true 1 0 1
  | 664 => omitAt J.toIndex true 1 0 2
  | 665 => omitAt J.toIndex true 1 0 3
  | 666 => omitAt J.toIndex true 1 0 4
  | 667 => omitAt J.toIndex true 1 0 5
  | 668 => omitAt J.toIndex true 1 2 0
  | 669 => omitAt J.toIndex true 1 2 1
  | 670 => omitAt J.toIndex true 1 2 2
  | 671 => omitAt J.toIndex true 1 2 3
  | 672 => omitAt J.toIndex true 1 2 4
  | 673 => omitAt J.toIndex true 1 2 5
  | 674 => omitAt J.toIndex true 1 3 0
  | 675 => omitAt J.toIndex true 1 3 1
  | 676 => omitAt J.toIndex true 1 3 2
  | 677 => omitAt J.toIndex true 1 3 3
  | 678 => omitAt J.toIndex true 1 3 4
  | 679 => omitAt J.toIndex true 1 3 5
  | 680 => omitAt J.toIndex true 1 4 0
  | 681 => omitAt J.toIndex true 1 4 1
  | 682 => omitAt J.toIndex true 1 4 2
  | 683 => omitAt J.toIndex true 1 4 3
  | 684 => omitAt J.toIndex true 1 4 4
  | 685 => omitAt J.toIndex true 1 4 5
  | 686 => omitAt J.toIndex true 1 5 0
  | 687 => omitAt J.toIndex true 1 5 1
  | 688 => omitAt J.toIndex true 1 5 2
  | 689 => omitAt J.toIndex true 1 5 3
  | 690 => omitAt J.toIndex true 1 5 4
  | 691 => omitAt J.toIndex true 1 5 5
  | 692 => omitAt J.toIndex true 1 6 0
  | 693 => omitAt J.toIndex true 1 6 1
  | 694 => omitAt J.toIndex true 1 6 2
  | 695 => omitAt J.toIndex true 1 6 3
  | 696 => omitAt J.toIndex true 1 6 4
  | 697 => omitAt J.toIndex true 1 6 5
  | 698 => J.r true 2 = 0
  | 699 => J.r true 2 = 1
  | 700 => J.r true 2 = 2
  | 701 => J.r true 2 = 3
  | 702 => J.r true 2 = 4
  | 703 => J.r true 2 = 5
  | 704 => ph J.toIndex true 2 0
  | 705 => ph J.toIndex true 2 1
  | 706 => ph J.toIndex true 2 2
  | 707 => ph J.toIndex true 2 3
  | 708 => omitAt J.toIndex true 2 0 0
  | 709 => omitAt J.toIndex true 2 0 1
  | 710 => omitAt J.toIndex true 2 0 2
  | 711 => omitAt J.toIndex true 2 0 3
  | 712 => omitAt J.toIndex true 2 0 4
  | 713 => omitAt J.toIndex true 2 0 5
  | 714 => omitAt J.toIndex true 2 1 0
  | 715 => omitAt J.toIndex true 2 1 1
  | 716 => omitAt J.toIndex true 2 1 2
  | 717 => omitAt J.toIndex true 2 1 3
  | 718 => omitAt J.toIndex true 2 1 4
  | 719 => omitAt J.toIndex true 2 1 5
  | 720 => omitAt J.toIndex true 2 3 0
  | 721 => omitAt J.toIndex true 2 3 1
  | 722 => omitAt J.toIndex true 2 3 2
  | 723 => omitAt J.toIndex true 2 3 3
  | 724 => omitAt J.toIndex true 2 3 4
  | 725 => omitAt J.toIndex true 2 3 5
  | 726 => omitAt J.toIndex true 2 4 0
  | 727 => omitAt J.toIndex true 2 4 1
  | 728 => omitAt J.toIndex true 2 4 2
  | 729 => omitAt J.toIndex true 2 4 3
  | 730 => omitAt J.toIndex true 2 4 4
  | 731 => omitAt J.toIndex true 2 4 5
  | 732 => omitAt J.toIndex true 2 5 0
  | 733 => omitAt J.toIndex true 2 5 1
  | 734 => omitAt J.toIndex true 2 5 2
  | 735 => omitAt J.toIndex true 2 5 3
  | 736 => omitAt J.toIndex true 2 5 4
  | 737 => omitAt J.toIndex true 2 5 5
  | 738 => omitAt J.toIndex true 2 6 0
  | 739 => omitAt J.toIndex true 2 6 1
  | 740 => omitAt J.toIndex true 2 6 2
  | 741 => omitAt J.toIndex true 2 6 3
  | 742 => omitAt J.toIndex true 2 6 4
  | 743 => omitAt J.toIndex true 2 6 5
  | 744 => J.r true 3 = 0
  | 745 => J.r true 3 = 1
  | 746 => J.r true 3 = 2
  | 747 => J.r true 3 = 3
  | 748 => J.r true 3 = 4
  | 749 => J.r true 3 = 5
  | 750 => ph J.toIndex true 3 0
  | 751 => ph J.toIndex true 3 1
  | 752 => ph J.toIndex true 3 2
  | 753 => ph J.toIndex true 3 3
  | 754 => omitAt J.toIndex true 3 0 0
  | 755 => omitAt J.toIndex true 3 0 1
  | 756 => omitAt J.toIndex true 3 0 2
  | 757 => omitAt J.toIndex true 3 0 3
  | 758 => omitAt J.toIndex true 3 0 4
  | 759 => omitAt J.toIndex true 3 0 5
  | 760 => omitAt J.toIndex true 3 1 0
  | 761 => omitAt J.toIndex true 3 1 1
  | 762 => omitAt J.toIndex true 3 1 2
  | 763 => omitAt J.toIndex true 3 1 3
  | 764 => omitAt J.toIndex true 3 1 4
  | 765 => omitAt J.toIndex true 3 1 5
  | 766 => omitAt J.toIndex true 3 2 0
  | 767 => omitAt J.toIndex true 3 2 1
  | 768 => omitAt J.toIndex true 3 2 2
  | 769 => omitAt J.toIndex true 3 2 3
  | 770 => omitAt J.toIndex true 3 2 4
  | 771 => omitAt J.toIndex true 3 2 5
  | 772 => omitAt J.toIndex true 3 4 0
  | 773 => omitAt J.toIndex true 3 4 1
  | 774 => omitAt J.toIndex true 3 4 2
  | 775 => omitAt J.toIndex true 3 4 3
  | 776 => omitAt J.toIndex true 3 4 4
  | 777 => omitAt J.toIndex true 3 4 5
  | 778 => omitAt J.toIndex true 3 5 0
  | 779 => omitAt J.toIndex true 3 5 1
  | 780 => omitAt J.toIndex true 3 5 2
  | 781 => omitAt J.toIndex true 3 5 3
  | 782 => omitAt J.toIndex true 3 5 4
  | 783 => omitAt J.toIndex true 3 5 5
  | 784 => omitAt J.toIndex true 3 6 0
  | 785 => omitAt J.toIndex true 3 6 1
  | 786 => omitAt J.toIndex true 3 6 2
  | 787 => omitAt J.toIndex true 3 6 3
  | 788 => omitAt J.toIndex true 3 6 4
  | 789 => omitAt J.toIndex true 3 6 5
  | 790 => J.r true 4 = 0
  | 791 => J.r true 4 = 1
  | 792 => J.r true 4 = 2
  | 793 => J.r true 4 = 3
  | 794 => J.r true 4 = 4
  | 795 => J.r true 4 = 5
  | 796 => ph J.toIndex true 4 0
  | 797 => ph J.toIndex true 4 1
  | 798 => ph J.toIndex true 4 2
  | 799 => ph J.toIndex true 4 3
  | 800 => omitAt J.toIndex true 4 0 0
  | 801 => omitAt J.toIndex true 4 0 1
  | 802 => omitAt J.toIndex true 4 0 2
  | 803 => omitAt J.toIndex true 4 0 3
  | 804 => omitAt J.toIndex true 4 0 4
  | 805 => omitAt J.toIndex true 4 0 5
  | 806 => omitAt J.toIndex true 4 1 0
  | 807 => omitAt J.toIndex true 4 1 1
  | 808 => omitAt J.toIndex true 4 1 2
  | 809 => omitAt J.toIndex true 4 1 3
  | 810 => omitAt J.toIndex true 4 1 4
  | 811 => omitAt J.toIndex true 4 1 5
  | 812 => omitAt J.toIndex true 4 2 0
  | 813 => omitAt J.toIndex true 4 2 1
  | 814 => omitAt J.toIndex true 4 2 2
  | 815 => omitAt J.toIndex true 4 2 3
  | 816 => omitAt J.toIndex true 4 2 4
  | 817 => omitAt J.toIndex true 4 2 5
  | 818 => omitAt J.toIndex true 4 3 0
  | 819 => omitAt J.toIndex true 4 3 1
  | 820 => omitAt J.toIndex true 4 3 2
  | 821 => omitAt J.toIndex true 4 3 3
  | 822 => omitAt J.toIndex true 4 3 4
  | 823 => omitAt J.toIndex true 4 3 5
  | 824 => omitAt J.toIndex true 4 5 0
  | 825 => omitAt J.toIndex true 4 5 1
  | 826 => omitAt J.toIndex true 4 5 2
  | 827 => omitAt J.toIndex true 4 5 3
  | 828 => omitAt J.toIndex true 4 5 4
  | 829 => omitAt J.toIndex true 4 5 5
  | 830 => omitAt J.toIndex true 4 6 0
  | 831 => omitAt J.toIndex true 4 6 1
  | 832 => omitAt J.toIndex true 4 6 2
  | 833 => omitAt J.toIndex true 4 6 3
  | 834 => omitAt J.toIndex true 4 6 4
  | 835 => omitAt J.toIndex true 4 6 5
  | 836 => J.r true 5 = 0
  | 837 => J.r true 5 = 1
  | 838 => J.r true 5 = 2
  | 839 => J.r true 5 = 3
  | 840 => J.r true 5 = 4
  | 841 => J.r true 5 = 5
  | 842 => ph J.toIndex true 5 0
  | 843 => ph J.toIndex true 5 1
  | 844 => ph J.toIndex true 5 2
  | 845 => ph J.toIndex true 5 3
  | 846 => omitAt J.toIndex true 5 0 0
  | 847 => omitAt J.toIndex true 5 0 1
  | 848 => omitAt J.toIndex true 5 0 2
  | 849 => omitAt J.toIndex true 5 0 3
  | 850 => omitAt J.toIndex true 5 0 4
  | 851 => omitAt J.toIndex true 5 0 5
  | 852 => omitAt J.toIndex true 5 1 0
  | 853 => omitAt J.toIndex true 5 1 1
  | 854 => omitAt J.toIndex true 5 1 2
  | 855 => omitAt J.toIndex true 5 1 3
  | 856 => omitAt J.toIndex true 5 1 4
  | 857 => omitAt J.toIndex true 5 1 5
  | 858 => omitAt J.toIndex true 5 2 0
  | 859 => omitAt J.toIndex true 5 2 1
  | 860 => omitAt J.toIndex true 5 2 2
  | 861 => omitAt J.toIndex true 5 2 3
  | 862 => omitAt J.toIndex true 5 2 4
  | 863 => omitAt J.toIndex true 5 2 5
  | 864 => omitAt J.toIndex true 5 3 0
  | 865 => omitAt J.toIndex true 5 3 1
  | 866 => omitAt J.toIndex true 5 3 2
  | 867 => omitAt J.toIndex true 5 3 3
  | 868 => omitAt J.toIndex true 5 3 4
  | 869 => omitAt J.toIndex true 5 3 5
  | 870 => omitAt J.toIndex true 5 4 0
  | 871 => omitAt J.toIndex true 5 4 1
  | 872 => omitAt J.toIndex true 5 4 2
  | 873 => omitAt J.toIndex true 5 4 3
  | 874 => omitAt J.toIndex true 5 4 4
  | 875 => omitAt J.toIndex true 5 4 5
  | 876 => omitAt J.toIndex true 5 6 0
  | 877 => omitAt J.toIndex true 5 6 1
  | 878 => omitAt J.toIndex true 5 6 2
  | 879 => omitAt J.toIndex true 5 6 3
  | 880 => omitAt J.toIndex true 5 6 4
  | 881 => omitAt J.toIndex true 5 6 5
  | 882 => J.r true 6 = 0
  | 883 => J.r true 6 = 1
  | 884 => J.r true 6 = 2
  | 885 => J.r true 6 = 3
  | 886 => J.r true 6 = 4
  | 887 => J.r true 6 = 5
  | 888 => ph J.toIndex true 6 0
  | 889 => ph J.toIndex true 6 1
  | 890 => ph J.toIndex true 6 2
  | 891 => ph J.toIndex true 6 3
  | 940 => own J.toIndex true 6 0
  | 941 => omitAt J.toIndex true 6 0 0
  | 942 => omitAt J.toIndex true 6 0 1
  | 943 => omitAt J.toIndex true 6 0 2
  | 944 => omitAt J.toIndex true 6 0 3
  | 945 => omitAt J.toIndex true 6 0 4
  | 946 => omitAt J.toIndex true 6 0 5
  | 947 => own J.toIndex true 6 1
  | 948 => omitAt J.toIndex true 6 1 0
  | 949 => omitAt J.toIndex true 6 1 1
  | 950 => omitAt J.toIndex true 6 1 2
  | 951 => omitAt J.toIndex true 6 1 3
  | 952 => omitAt J.toIndex true 6 1 4
  | 953 => omitAt J.toIndex true 6 1 5
  | 954 => own J.toIndex true 6 2
  | 955 => omitAt J.toIndex true 6 2 0
  | 956 => omitAt J.toIndex true 6 2 1
  | 957 => omitAt J.toIndex true 6 2 2
  | 958 => omitAt J.toIndex true 6 2 3
  | 959 => omitAt J.toIndex true 6 2 4
  | 960 => omitAt J.toIndex true 6 2 5
  | 961 => own J.toIndex true 6 3
  | 962 => omitAt J.toIndex true 6 3 0
  | 963 => omitAt J.toIndex true 6 3 1
  | 964 => omitAt J.toIndex true 6 3 2
  | 965 => omitAt J.toIndex true 6 3 3
  | 966 => omitAt J.toIndex true 6 3 4
  | 967 => omitAt J.toIndex true 6 3 5
  | 968 => own J.toIndex true 6 4
  | 969 => omitAt J.toIndex true 6 4 0
  | 970 => omitAt J.toIndex true 6 4 1
  | 971 => omitAt J.toIndex true 6 4 2
  | 972 => omitAt J.toIndex true 6 4 3
  | 973 => omitAt J.toIndex true 6 4 4
  | 974 => omitAt J.toIndex true 6 4 5
  | 975 => own J.toIndex true 6 5
  | 976 => omitAt J.toIndex true 6 5 0
  | 977 => omitAt J.toIndex true 6 5 1
  | 978 => omitAt J.toIndex true 6 5 2
  | 979 => omitAt J.toIndex true 6 5 3
  | 980 => omitAt J.toIndex true 6 5 4
  | 981 => omitAt J.toIndex true 6 5 5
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

theorem cutPPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPP {P0 P1 P2 P3 P4 P5 P6 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6)) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutN {P0 : Prop} (bad : P0 → False) : ¬ P0 := by
  classical
  exact if a0 : P0 then (False.elim (bad a0)) else (let z := a0; z)

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNP {P0 P1 P2 : Prop} (bad : P0 → P1 → ¬ P2 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))
theorem selected {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,2,1⟩ : Shape)) (d p r) (hp : p < (⟨6,2,1⟩ : Shape).n d) (h : J.r d p = r) : loc J.toIndex d p r := h ▸ J.localizes d p hp
theorem none0 {P : Nat → Prop} (some : ∃ r, (⟨6,2,1⟩ : Shape).allowed false r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 6) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 4 ∨ (6 ≤ r ∧ r < 7) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none1 {P : Nat → Prop} (some : ∃ r, (⟨6,2,1⟩ : Shape).allowed true r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) (h5 : ¬P 5) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 4 ∨ (4 ≤ r ∧ r < 6) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none2 {P : Nat → Prop} (some : ∃ r < 4, P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) : False := by
  obtain ⟨r,ok,yes⟩ := some
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> contradiction

end Cached8101.CP621Trace
