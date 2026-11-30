import PEqualNP.Research.L_meta_8101.L_meta_8101_P6RecipDiagram
import PEqualNP.Research.L_meta_8101.L_meta_8101_RX611TraceInput
namespace Cached8101.RX611Trace
open RecipSix
set_option maxRecDepth 8000
set_option linter.unusedVariables false
def value (D : Diagram true true) (n : Nat) : Prop :=
  if n < 229 then
    if n < 115 then
      if n < 58 then
        if n < 29 then
          if n < 15 then
            if n < 8 then
              if n < 4 then
                if n < 2 then
                  if n = 1 then 0∈D.adj 0 else False
                else
                  if n < 3 then
                    if n = 2 then 1∈D.adj 0 else False
                  else
                    if n = 3 then 2∈D.adj 0 else False
              else
                if n < 6 then
                  if n < 5 then
                    if n = 4 then 3∈D.adj 0 else False
                  else
                    if n = 5 then 4∈D.adj 0 else False
                else
                  if n < 7 then
                    if n = 6 then 5∈D.adj 0 else False
                  else
                    if n = 7 then 6∈D.adj 0 else False
            else
              if n < 11 then
                if n < 9 then
                  if n = 8 then 7∈D.adj 0 else False
                else
                  if n < 10 then
                    if n = 9 then 0∈D.adj 1 else False
                  else
                    if n = 10 then 1∈D.adj 1 else False
              else
                if n < 13 then
                  if n < 12 then
                    if n = 11 then 2∈D.adj 1 else False
                  else
                    if n = 12 then 3∈D.adj 1 else False
                else
                  if n < 14 then
                    if n = 13 then 4∈D.adj 1 else False
                  else
                    if n = 14 then 5∈D.adj 1 else False
          else
            if n < 22 then
              if n < 18 then
                if n < 16 then
                  if n = 15 then 6∈D.adj 1 else False
                else
                  if n < 17 then
                    if n = 16 then 7∈D.adj 1 else False
                  else
                    if n = 17 then 0∈D.adj 2 else False
              else
                if n < 20 then
                  if n < 19 then
                    if n = 18 then 1∈D.adj 2 else False
                  else
                    if n = 19 then 2∈D.adj 2 else False
                else
                  if n < 21 then
                    if n = 20 then 3∈D.adj 2 else False
                  else
                    if n = 21 then 4∈D.adj 2 else False
            else
              if n < 25 then
                if n < 23 then
                  if n = 22 then 5∈D.adj 2 else False
                else
                  if n < 24 then
                    if n = 23 then 6∈D.adj 2 else False
                  else
                    if n = 24 then 7∈D.adj 2 else False
              else
                if n < 27 then
                  if n < 26 then
                    if n = 25 then 0∈D.adj 3 else False
                  else
                    if n = 26 then 1∈D.adj 3 else False
                else
                  if n < 28 then
                    if n = 27 then 2∈D.adj 3 else False
                  else
                    if n = 28 then 3∈D.adj 3 else False
        else
          if n < 43 then
            if n < 36 then
              if n < 32 then
                if n < 30 then
                  if n = 29 then 4∈D.adj 3 else False
                else
                  if n < 31 then
                    if n = 30 then 5∈D.adj 3 else False
                  else
                    if n = 31 then 6∈D.adj 3 else False
              else
                if n < 34 then
                  if n < 33 then
                    if n = 32 then 7∈D.adj 3 else False
                  else
                    if n = 33 then 0∈D.adj 4 else False
                else
                  if n < 35 then
                    if n = 34 then 1∈D.adj 4 else False
                  else
                    if n = 35 then 2∈D.adj 4 else False
            else
              if n < 39 then
                if n < 37 then
                  if n = 36 then 3∈D.adj 4 else False
                else
                  if n < 38 then
                    if n = 37 then 4∈D.adj 4 else False
                  else
                    if n = 38 then 5∈D.adj 4 else False
              else
                if n < 41 then
                  if n < 40 then
                    if n = 39 then 6∈D.adj 4 else False
                  else
                    if n = 40 then 7∈D.adj 4 else False
                else
                  if n < 42 then
                    if n = 41 then 0∈D.adj 5 else False
                  else
                    if n = 42 then 1∈D.adj 5 else False
          else
            if n < 50 then
              if n < 46 then
                if n < 44 then
                  if n = 43 then 2∈D.adj 5 else False
                else
                  if n < 45 then
                    if n = 44 then 3∈D.adj 5 else False
                  else
                    if n = 45 then 4∈D.adj 5 else False
              else
                if n < 48 then
                  if n < 47 then
                    if n = 46 then 5∈D.adj 5 else False
                  else
                    if n = 47 then 6∈D.adj 5 else False
                else
                  if n < 49 then
                    if n = 48 then 7∈D.adj 5 else False
                  else
                    if n = 49 then 0∈D.adj 6 else False
            else
              if n < 54 then
                if n < 52 then
                  if n < 51 then
                    if n = 50 then 1∈D.adj 6 else False
                  else
                    if n = 51 then 2∈D.adj 6 else False
                else
                  if n < 53 then
                    if n = 52 then 3∈D.adj 6 else False
                  else
                    if n = 53 then 4∈D.adj 6 else False
              else
                if n < 56 then
                  if n < 55 then
                    if n = 54 then 5∈D.adj 6 else False
                  else
                    if n = 55 then 6∈D.adj 6 else False
                else
                  if n < 57 then
                    if n = 56 then 7∈D.adj 6 else False
                  else
                    if n = 57 then 0∈D.adj 7 else False
      else
        if n < 86 then
          if n < 72 then
            if n < 65 then
              if n < 61 then
                if n < 59 then
                  if n = 58 then 1∈D.adj 7 else False
                else
                  if n < 60 then
                    if n = 59 then 2∈D.adj 7 else False
                  else
                    if n = 60 then 3∈D.adj 7 else False
              else
                if n < 63 then
                  if n < 62 then
                    if n = 61 then 4∈D.adj 7 else False
                  else
                    if n = 62 then 5∈D.adj 7 else False
                else
                  if n < 64 then
                    if n = 63 then 6∈D.adj 7 else False
                  else
                    if n = 64 then 7∈D.adj 7 else False
            else
              if n < 68 then
                if n < 66 then
                  if n = 65 then 0∈D.adj 8 else False
                else
                  if n < 67 then
                    if n = 66 then 1∈D.adj 8 else False
                  else
                    if n = 67 then 2∈D.adj 8 else False
              else
                if n < 70 then
                  if n < 69 then
                    if n = 68 then 3∈D.adj 8 else False
                  else
                    if n = 69 then 4∈D.adj 8 else False
                else
                  if n < 71 then
                    if n = 70 then 5∈D.adj 8 else False
                  else
                    if n = 71 then 6∈D.adj 8 else False
          else
            if n < 79 then
              if n < 75 then
                if n < 73 then
                  if n = 72 then 7∈D.adj 8 else False
                else
                  if n < 74 then
                    if n = 73 then 0∈D.miss 3 else False
                  else
                    if n = 74 then 1∈D.miss 3 else False
              else
                if n < 77 then
                  if n < 76 then
                    if n = 75 then 2∈D.miss 3 else False
                  else
                    if n = 76 then 3∈D.miss 3 else False
                else
                  if n < 78 then
                    if n = 77 then 4∈D.miss 3 else False
                  else
                    if n = 78 then 5∈D.miss 3 else False
            else
              if n < 82 then
                if n < 80 then
                  if n = 79 then 6∈D.miss 3 else False
                else
                  if n < 81 then
                    if n = 80 then 7∈D.miss 3 else False
                  else
                    if n = 81 then 0∈D.miss 4 else False
              else
                if n < 84 then
                  if n < 83 then
                    if n = 82 then 1∈D.miss 4 else False
                  else
                    if n = 83 then 2∈D.miss 4 else False
                else
                  if n < 85 then
                    if n = 84 then 3∈D.miss 4 else False
                  else
                    if n = 85 then 4∈D.miss 4 else False
        else
          if n < 100 then
            if n < 93 then
              if n < 89 then
                if n < 87 then
                  if n = 86 then 5∈D.miss 4 else False
                else
                  if n < 88 then
                    if n = 87 then 6∈D.miss 4 else False
                  else
                    if n = 88 then 7∈D.miss 4 else False
              else
                if n < 91 then
                  if n < 90 then
                    if n = 89 then 0∈D.hold 0 else False
                  else
                    if n = 90 then 0∈D.hold 1 else False
                else
                  if n < 92 then
                    if n = 91 then 0∈D.hold 2 else False
                  else
                    if n = 92 then 0∈D.hold 3 else False
            else
              if n < 96 then
                if n < 94 then
                  if n = 93 then 0∈D.hold 4 else False
                else
                  if n < 95 then
                    if n = 94 then RecipSix.route D 0 0 else False
                  else
                    if n = 95 then 1∈D.hold 0 else False
              else
                if n < 98 then
                  if n < 97 then
                    if n = 96 then 2∈D.hold 0 else False
                  else
                    if n = 97 then 3∈D.hold 0 else False
                else
                  if n < 99 then
                    if n = 98 then 4∈D.hold 0 else False
                  else
                    if n = 99 then 5∈D.hold 0 else False
          else
            if n < 107 then
              if n < 103 then
                if n < 101 then
                  if n = 100 then 6∈D.hold 0 else False
                else
                  if n < 102 then
                    if n = 101 then 7∈D.hold 0 else False
                  else
                    if n = 102 then RecipSix.route D 0 1 else False
              else
                if n < 105 then
                  if n < 104 then
                    if n = 103 then 1∈D.hold 1 else False
                  else
                    if n = 104 then 2∈D.hold 1 else False
                else
                  if n < 106 then
                    if n = 105 then 3∈D.hold 1 else False
                  else
                    if n = 106 then 4∈D.hold 1 else False
            else
              if n < 111 then
                if n < 109 then
                  if n < 108 then
                    if n = 107 then 5∈D.hold 1 else False
                  else
                    if n = 108 then 6∈D.hold 1 else False
                else
                  if n < 110 then
                    if n = 109 then 7∈D.hold 1 else False
                  else
                    if n = 110 then RecipSix.route D 0 2 else False
              else
                if n < 113 then
                  if n < 112 then
                    if n = 111 then 1∈D.hold 2 else False
                  else
                    if n = 112 then 2∈D.hold 2 else False
                else
                  if n < 114 then
                    if n = 113 then 3∈D.hold 2 else False
                  else
                    if n = 114 then 4∈D.hold 2 else False
    else
      if n < 172 then
        if n < 143 then
          if n < 129 then
            if n < 122 then
              if n < 118 then
                if n < 116 then
                  if n = 115 then 5∈D.hold 2 else False
                else
                  if n < 117 then
                    if n = 116 then 6∈D.hold 2 else False
                  else
                    if n = 117 then 7∈D.hold 2 else False
              else
                if n < 120 then
                  if n < 119 then
                    if n = 118 then RecipSix.route D 0 3 else False
                  else
                    if n = 119 then 1∈D.hold 3 else False
                else
                  if n < 121 then
                    if n = 120 then 2∈D.hold 3 else False
                  else
                    if n = 121 then 3∈D.hold 3 else False
            else
              if n < 125 then
                if n < 123 then
                  if n = 122 then 4∈D.hold 3 else False
                else
                  if n < 124 then
                    if n = 123 then 5∈D.hold 3 else False
                  else
                    if n = 124 then 6∈D.hold 3 else False
              else
                if n < 127 then
                  if n < 126 then
                    if n = 125 then 7∈D.hold 3 else False
                  else
                    if n = 126 then RecipSix.route D 0 4 else False
                else
                  if n < 128 then
                    if n = 127 then 1∈D.hold 4 else False
                  else
                    if n = 128 then 2∈D.hold 4 else False
          else
            if n < 136 then
              if n < 132 then
                if n < 130 then
                  if n = 129 then 3∈D.hold 4 else False
                else
                  if n < 131 then
                    if n = 130 then 4∈D.hold 4 else False
                  else
                    if n = 131 then 5∈D.hold 4 else False
              else
                if n < 134 then
                  if n < 133 then
                    if n = 132 then 6∈D.hold 4 else False
                  else
                    if n = 133 then 7∈D.hold 4 else False
                else
                  if n < 135 then
                    if n = 134 then RecipSix.hit D 0 1 0 else False
                  else
                    if n = 135 then RecipSix.hit D 0 1 1 else False
            else
              if n < 139 then
                if n < 137 then
                  if n = 136 then RecipSix.hit D 0 1 2 else False
                else
                  if n < 138 then
                    if n = 137 then RecipSix.hit D 0 1 3 else False
                  else
                    if n = 138 then RecipSix.hit D 0 1 4 else False
              else
                if n < 141 then
                  if n < 140 then
                    if n = 139 then RecipSix.hit D 0 2 0 else False
                  else
                    if n = 140 then RecipSix.hit D 0 2 1 else False
                else
                  if n < 142 then
                    if n = 141 then RecipSix.hit D 0 2 2 else False
                  else
                    if n = 142 then RecipSix.hit D 0 2 3 else False
        else
          if n < 157 then
            if n < 150 then
              if n < 146 then
                if n < 144 then
                  if n = 143 then RecipSix.hit D 0 2 4 else False
                else
                  if n < 145 then
                    if n = 144 then RecipSix.hit D 0 3 0 else False
                  else
                    if n = 145 then RecipSix.hit D 0 3 1 else False
              else
                if n < 148 then
                  if n < 147 then
                    if n = 146 then RecipSix.hit D 0 3 2 else False
                  else
                    if n = 147 then RecipSix.hit D 0 3 3 else False
                else
                  if n < 149 then
                    if n = 148 then RecipSix.hit D 0 3 4 else False
                  else
                    if n = 149 then RecipSix.hit D 0 4 0 else False
            else
              if n < 153 then
                if n < 151 then
                  if n = 150 then RecipSix.hit D 0 4 1 else False
                else
                  if n < 152 then
                    if n = 151 then RecipSix.hit D 0 4 2 else False
                  else
                    if n = 152 then RecipSix.hit D 0 4 3 else False
              else
                if n < 155 then
                  if n < 154 then
                    if n = 153 then RecipSix.hit D 0 4 4 else False
                  else
                    if n = 154 then RecipSix.hit D 0 5 0 else False
                else
                  if n < 156 then
                    if n = 155 then RecipSix.hit D 0 5 1 else False
                  else
                    if n = 156 then RecipSix.hit D 0 5 2 else False
          else
            if n < 164 then
              if n < 160 then
                if n < 158 then
                  if n = 157 then RecipSix.hit D 0 5 3 else False
                else
                  if n < 159 then
                    if n = 158 then RecipSix.hit D 0 5 4 else False
                  else
                    if n = 159 then RecipSix.hit D 0 6 0 else False
              else
                if n < 162 then
                  if n < 161 then
                    if n = 160 then RecipSix.hit D 0 6 1 else False
                  else
                    if n = 161 then RecipSix.hit D 0 6 2 else False
                else
                  if n < 163 then
                    if n = 162 then RecipSix.hit D 0 6 3 else False
                  else
                    if n = 163 then RecipSix.hit D 0 6 4 else False
            else
              if n < 168 then
                if n < 166 then
                  if n < 165 then
                    if n = 164 then RecipSix.hit D 0 7 0 else False
                  else
                    if n = 165 then RecipSix.hit D 0 7 1 else False
                else
                  if n < 167 then
                    if n = 166 then RecipSix.hit D 0 7 2 else False
                  else
                    if n = 167 then RecipSix.hit D 0 7 3 else False
              else
                if n < 170 then
                  if n < 169 then
                    if n = 168 then RecipSix.hit D 0 7 4 else False
                  else
                    if n = 169 then RecipSix.route D 1 0 else False
                else
                  if n < 171 then
                    if n = 170 then RecipSix.route D 1 1 else False
                  else
                    if n = 171 then RecipSix.route D 1 2 else False
      else
        if n < 200 then
          if n < 186 then
            if n < 179 then
              if n < 175 then
                if n < 173 then
                  if n = 172 then RecipSix.route D 1 3 else False
                else
                  if n < 174 then
                    if n = 173 then RecipSix.route D 1 4 else False
                  else
                    if n = 174 then RecipSix.hit D 1 0 0 else False
              else
                if n < 177 then
                  if n < 176 then
                    if n = 175 then RecipSix.hit D 1 0 1 else False
                  else
                    if n = 176 then RecipSix.hit D 1 0 2 else False
                else
                  if n < 178 then
                    if n = 177 then RecipSix.hit D 1 0 3 else False
                  else
                    if n = 178 then RecipSix.hit D 1 0 4 else False
            else
              if n < 182 then
                if n < 180 then
                  if n = 179 then RecipSix.hit D 1 2 0 else False
                else
                  if n < 181 then
                    if n = 180 then RecipSix.hit D 1 2 1 else False
                  else
                    if n = 181 then RecipSix.hit D 1 2 2 else False
              else
                if n < 184 then
                  if n < 183 then
                    if n = 182 then RecipSix.hit D 1 2 3 else False
                  else
                    if n = 183 then RecipSix.hit D 1 2 4 else False
                else
                  if n < 185 then
                    if n = 184 then RecipSix.hit D 1 3 0 else False
                  else
                    if n = 185 then RecipSix.hit D 1 3 1 else False
          else
            if n < 193 then
              if n < 189 then
                if n < 187 then
                  if n = 186 then RecipSix.hit D 1 3 2 else False
                else
                  if n < 188 then
                    if n = 187 then RecipSix.hit D 1 3 3 else False
                  else
                    if n = 188 then RecipSix.hit D 1 3 4 else False
              else
                if n < 191 then
                  if n < 190 then
                    if n = 189 then RecipSix.hit D 1 4 0 else False
                  else
                    if n = 190 then RecipSix.hit D 1 4 1 else False
                else
                  if n < 192 then
                    if n = 191 then RecipSix.hit D 1 4 2 else False
                  else
                    if n = 192 then RecipSix.hit D 1 4 3 else False
            else
              if n < 196 then
                if n < 194 then
                  if n = 193 then RecipSix.hit D 1 4 4 else False
                else
                  if n < 195 then
                    if n = 194 then RecipSix.hit D 1 5 0 else False
                  else
                    if n = 195 then RecipSix.hit D 1 5 1 else False
              else
                if n < 198 then
                  if n < 197 then
                    if n = 196 then RecipSix.hit D 1 5 2 else False
                  else
                    if n = 197 then RecipSix.hit D 1 5 3 else False
                else
                  if n < 199 then
                    if n = 198 then RecipSix.hit D 1 5 4 else False
                  else
                    if n = 199 then RecipSix.hit D 1 6 0 else False
        else
          if n < 214 then
            if n < 207 then
              if n < 203 then
                if n < 201 then
                  if n = 200 then RecipSix.hit D 1 6 1 else False
                else
                  if n < 202 then
                    if n = 201 then RecipSix.hit D 1 6 2 else False
                  else
                    if n = 202 then RecipSix.hit D 1 6 3 else False
              else
                if n < 205 then
                  if n < 204 then
                    if n = 203 then RecipSix.hit D 1 6 4 else False
                  else
                    if n = 204 then RecipSix.hit D 1 7 0 else False
                else
                  if n < 206 then
                    if n = 205 then RecipSix.hit D 1 7 1 else False
                  else
                    if n = 206 then RecipSix.hit D 1 7 2 else False
            else
              if n < 210 then
                if n < 208 then
                  if n = 207 then RecipSix.hit D 1 7 3 else False
                else
                  if n < 209 then
                    if n = 208 then RecipSix.hit D 1 7 4 else False
                  else
                    if n = 209 then RecipSix.route D 2 0 else False
              else
                if n < 212 then
                  if n < 211 then
                    if n = 210 then RecipSix.route D 2 1 else False
                  else
                    if n = 211 then RecipSix.route D 2 2 else False
                else
                  if n < 213 then
                    if n = 212 then RecipSix.route D 2 3 else False
                  else
                    if n = 213 then RecipSix.route D 2 4 else False
          else
            if n < 221 then
              if n < 217 then
                if n < 215 then
                  if n = 214 then RecipSix.hit D 2 0 0 else False
                else
                  if n < 216 then
                    if n = 215 then RecipSix.hit D 2 0 1 else False
                  else
                    if n = 216 then RecipSix.hit D 2 0 2 else False
              else
                if n < 219 then
                  if n < 218 then
                    if n = 217 then RecipSix.hit D 2 0 3 else False
                  else
                    if n = 218 then RecipSix.hit D 2 0 4 else False
                else
                  if n < 220 then
                    if n = 219 then RecipSix.hit D 2 1 0 else False
                  else
                    if n = 220 then RecipSix.hit D 2 1 1 else False
            else
              if n < 225 then
                if n < 223 then
                  if n < 222 then
                    if n = 221 then RecipSix.hit D 2 1 2 else False
                  else
                    if n = 222 then RecipSix.hit D 2 1 3 else False
                else
                  if n < 224 then
                    if n = 223 then RecipSix.hit D 2 1 4 else False
                  else
                    if n = 224 then RecipSix.hit D 2 3 0 else False
              else
                if n < 227 then
                  if n < 226 then
                    if n = 225 then RecipSix.hit D 2 3 1 else False
                  else
                    if n = 226 then RecipSix.hit D 2 3 2 else False
                else
                  if n < 228 then
                    if n = 227 then RecipSix.hit D 2 3 3 else False
                  else
                    if n = 228 then RecipSix.hit D 2 3 4 else False
  else
    if n < 343 then
      if n < 286 then
        if n < 257 then
          if n < 243 then
            if n < 236 then
              if n < 232 then
                if n < 230 then
                  if n = 229 then RecipSix.hit D 2 4 0 else False
                else
                  if n < 231 then
                    if n = 230 then RecipSix.hit D 2 4 1 else False
                  else
                    if n = 231 then RecipSix.hit D 2 4 2 else False
              else
                if n < 234 then
                  if n < 233 then
                    if n = 232 then RecipSix.hit D 2 4 3 else False
                  else
                    if n = 233 then RecipSix.hit D 2 4 4 else False
                else
                  if n < 235 then
                    if n = 234 then RecipSix.hit D 2 5 0 else False
                  else
                    if n = 235 then RecipSix.hit D 2 5 1 else False
            else
              if n < 239 then
                if n < 237 then
                  if n = 236 then RecipSix.hit D 2 5 2 else False
                else
                  if n < 238 then
                    if n = 237 then RecipSix.hit D 2 5 3 else False
                  else
                    if n = 238 then RecipSix.hit D 2 5 4 else False
              else
                if n < 241 then
                  if n < 240 then
                    if n = 239 then RecipSix.hit D 2 6 0 else False
                  else
                    if n = 240 then RecipSix.hit D 2 6 1 else False
                else
                  if n < 242 then
                    if n = 241 then RecipSix.hit D 2 6 2 else False
                  else
                    if n = 242 then RecipSix.hit D 2 6 3 else False
          else
            if n < 250 then
              if n < 246 then
                if n < 244 then
                  if n = 243 then RecipSix.hit D 2 6 4 else False
                else
                  if n < 245 then
                    if n = 244 then RecipSix.hit D 2 7 0 else False
                  else
                    if n = 245 then RecipSix.hit D 2 7 1 else False
              else
                if n < 248 then
                  if n < 247 then
                    if n = 246 then RecipSix.hit D 2 7 2 else False
                  else
                    if n = 247 then RecipSix.hit D 2 7 3 else False
                else
                  if n < 249 then
                    if n = 248 then RecipSix.hit D 2 7 4 else False
                  else
                    if n = 249 then RecipSix.route D 3 0 else False
            else
              if n < 253 then
                if n < 251 then
                  if n = 250 then RecipSix.route D 3 1 else False
                else
                  if n < 252 then
                    if n = 251 then RecipSix.route D 3 2 else False
                  else
                    if n = 252 then RecipSix.route D 3 3 else False
              else
                if n < 255 then
                  if n < 254 then
                    if n = 253 then RecipSix.route D 3 4 else False
                  else
                    if n = 254 then RecipSix.hit D 3 0 0 else False
                else
                  if n < 256 then
                    if n = 255 then RecipSix.hit D 3 0 1 else False
                  else
                    if n = 256 then RecipSix.hit D 3 0 2 else False
        else
          if n < 271 then
            if n < 264 then
              if n < 260 then
                if n < 258 then
                  if n = 257 then RecipSix.hit D 3 0 3 else False
                else
                  if n < 259 then
                    if n = 258 then RecipSix.hit D 3 0 4 else False
                  else
                    if n = 259 then RecipSix.hit D 3 1 0 else False
              else
                if n < 262 then
                  if n < 261 then
                    if n = 260 then RecipSix.hit D 3 1 1 else False
                  else
                    if n = 261 then RecipSix.hit D 3 1 2 else False
                else
                  if n < 263 then
                    if n = 262 then RecipSix.hit D 3 1 3 else False
                  else
                    if n = 263 then RecipSix.hit D 3 1 4 else False
            else
              if n < 267 then
                if n < 265 then
                  if n = 264 then RecipSix.hit D 3 2 0 else False
                else
                  if n < 266 then
                    if n = 265 then RecipSix.hit D 3 2 1 else False
                  else
                    if n = 266 then RecipSix.hit D 3 2 2 else False
              else
                if n < 269 then
                  if n < 268 then
                    if n = 267 then RecipSix.hit D 3 2 3 else False
                  else
                    if n = 268 then RecipSix.hit D 3 2 4 else False
                else
                  if n < 270 then
                    if n = 269 then RecipSix.hit D 3 4 0 else False
                  else
                    if n = 270 then RecipSix.hit D 3 4 1 else False
          else
            if n < 278 then
              if n < 274 then
                if n < 272 then
                  if n = 271 then RecipSix.hit D 3 4 2 else False
                else
                  if n < 273 then
                    if n = 272 then RecipSix.hit D 3 4 3 else False
                  else
                    if n = 273 then RecipSix.hit D 3 4 4 else False
              else
                if n < 276 then
                  if n < 275 then
                    if n = 274 then RecipSix.hit D 3 5 0 else False
                  else
                    if n = 275 then RecipSix.hit D 3 5 1 else False
                else
                  if n < 277 then
                    if n = 276 then RecipSix.hit D 3 5 2 else False
                  else
                    if n = 277 then RecipSix.hit D 3 5 3 else False
            else
              if n < 282 then
                if n < 280 then
                  if n < 279 then
                    if n = 278 then RecipSix.hit D 3 5 4 else False
                  else
                    if n = 279 then RecipSix.hit D 3 6 0 else False
                else
                  if n < 281 then
                    if n = 280 then RecipSix.hit D 3 6 1 else False
                  else
                    if n = 281 then RecipSix.hit D 3 6 2 else False
              else
                if n < 284 then
                  if n < 283 then
                    if n = 282 then RecipSix.hit D 3 6 3 else False
                  else
                    if n = 283 then RecipSix.hit D 3 6 4 else False
                else
                  if n < 285 then
                    if n = 284 then RecipSix.hit D 3 7 0 else False
                  else
                    if n = 285 then RecipSix.hit D 3 7 1 else False
      else
        if n < 314 then
          if n < 300 then
            if n < 293 then
              if n < 289 then
                if n < 287 then
                  if n = 286 then RecipSix.hit D 3 7 2 else False
                else
                  if n < 288 then
                    if n = 287 then RecipSix.hit D 3 7 3 else False
                  else
                    if n = 288 then RecipSix.hit D 3 7 4 else False
              else
                if n < 291 then
                  if n < 290 then
                    if n = 289 then RecipSix.route D 4 0 else False
                  else
                    if n = 290 then RecipSix.route D 4 1 else False
                else
                  if n < 292 then
                    if n = 291 then RecipSix.route D 4 2 else False
                  else
                    if n = 292 then RecipSix.route D 4 3 else False
            else
              if n < 296 then
                if n < 294 then
                  if n = 293 then RecipSix.route D 4 4 else False
                else
                  if n < 295 then
                    if n = 294 then RecipSix.hit D 4 0 0 else False
                  else
                    if n = 295 then RecipSix.hit D 4 0 1 else False
              else
                if n < 298 then
                  if n < 297 then
                    if n = 296 then RecipSix.hit D 4 0 2 else False
                  else
                    if n = 297 then RecipSix.hit D 4 0 3 else False
                else
                  if n < 299 then
                    if n = 298 then RecipSix.hit D 4 0 4 else False
                  else
                    if n = 299 then RecipSix.hit D 4 1 0 else False
          else
            if n < 307 then
              if n < 303 then
                if n < 301 then
                  if n = 300 then RecipSix.hit D 4 1 1 else False
                else
                  if n < 302 then
                    if n = 301 then RecipSix.hit D 4 1 2 else False
                  else
                    if n = 302 then RecipSix.hit D 4 1 3 else False
              else
                if n < 305 then
                  if n < 304 then
                    if n = 303 then RecipSix.hit D 4 1 4 else False
                  else
                    if n = 304 then RecipSix.hit D 4 2 0 else False
                else
                  if n < 306 then
                    if n = 305 then RecipSix.hit D 4 2 1 else False
                  else
                    if n = 306 then RecipSix.hit D 4 2 2 else False
            else
              if n < 310 then
                if n < 308 then
                  if n = 307 then RecipSix.hit D 4 2 3 else False
                else
                  if n < 309 then
                    if n = 308 then RecipSix.hit D 4 2 4 else False
                  else
                    if n = 309 then RecipSix.hit D 4 3 0 else False
              else
                if n < 312 then
                  if n < 311 then
                    if n = 310 then RecipSix.hit D 4 3 1 else False
                  else
                    if n = 311 then RecipSix.hit D 4 3 2 else False
                else
                  if n < 313 then
                    if n = 312 then RecipSix.hit D 4 3 3 else False
                  else
                    if n = 313 then RecipSix.hit D 4 3 4 else False
        else
          if n < 328 then
            if n < 321 then
              if n < 317 then
                if n < 315 then
                  if n = 314 then RecipSix.hit D 4 5 0 else False
                else
                  if n < 316 then
                    if n = 315 then RecipSix.hit D 4 5 1 else False
                  else
                    if n = 316 then RecipSix.hit D 4 5 2 else False
              else
                if n < 319 then
                  if n < 318 then
                    if n = 317 then RecipSix.hit D 4 5 3 else False
                  else
                    if n = 318 then RecipSix.hit D 4 5 4 else False
                else
                  if n < 320 then
                    if n = 319 then RecipSix.hit D 4 6 0 else False
                  else
                    if n = 320 then RecipSix.hit D 4 6 1 else False
            else
              if n < 324 then
                if n < 322 then
                  if n = 321 then RecipSix.hit D 4 6 2 else False
                else
                  if n < 323 then
                    if n = 322 then RecipSix.hit D 4 6 3 else False
                  else
                    if n = 323 then RecipSix.hit D 4 6 4 else False
              else
                if n < 326 then
                  if n < 325 then
                    if n = 324 then RecipSix.hit D 4 7 0 else False
                  else
                    if n = 325 then RecipSix.hit D 4 7 1 else False
                else
                  if n < 327 then
                    if n = 326 then RecipSix.hit D 4 7 2 else False
                  else
                    if n = 327 then RecipSix.hit D 4 7 3 else False
          else
            if n < 335 then
              if n < 331 then
                if n < 329 then
                  if n = 328 then RecipSix.hit D 4 7 4 else False
                else
                  if n < 330 then
                    if n = 329 then RecipSix.route D 5 0 else False
                  else
                    if n = 330 then RecipSix.route D 5 1 else False
              else
                if n < 333 then
                  if n < 332 then
                    if n = 331 then RecipSix.route D 5 2 else False
                  else
                    if n = 332 then RecipSix.route D 5 3 else False
                else
                  if n < 334 then
                    if n = 333 then RecipSix.route D 5 4 else False
                  else
                    if n = 334 then RecipSix.hit D 5 0 0 else False
            else
              if n < 339 then
                if n < 337 then
                  if n < 336 then
                    if n = 335 then RecipSix.hit D 5 0 1 else False
                  else
                    if n = 336 then RecipSix.hit D 5 0 2 else False
                else
                  if n < 338 then
                    if n = 337 then RecipSix.hit D 5 0 3 else False
                  else
                    if n = 338 then RecipSix.hit D 5 0 4 else False
              else
                if n < 341 then
                  if n < 340 then
                    if n = 339 then RecipSix.hit D 5 1 0 else False
                  else
                    if n = 340 then RecipSix.hit D 5 1 1 else False
                else
                  if n < 342 then
                    if n = 341 then RecipSix.hit D 5 1 2 else False
                  else
                    if n = 342 then RecipSix.hit D 5 1 3 else False
    else
      if n < 400 then
        if n < 371 then
          if n < 357 then
            if n < 350 then
              if n < 346 then
                if n < 344 then
                  if n = 343 then RecipSix.hit D 5 1 4 else False
                else
                  if n < 345 then
                    if n = 344 then RecipSix.hit D 5 2 0 else False
                  else
                    if n = 345 then RecipSix.hit D 5 2 1 else False
              else
                if n < 348 then
                  if n < 347 then
                    if n = 346 then RecipSix.hit D 5 2 2 else False
                  else
                    if n = 347 then RecipSix.hit D 5 2 3 else False
                else
                  if n < 349 then
                    if n = 348 then RecipSix.hit D 5 2 4 else False
                  else
                    if n = 349 then RecipSix.hit D 5 3 0 else False
            else
              if n < 353 then
                if n < 351 then
                  if n = 350 then RecipSix.hit D 5 3 1 else False
                else
                  if n < 352 then
                    if n = 351 then RecipSix.hit D 5 3 2 else False
                  else
                    if n = 352 then RecipSix.hit D 5 3 3 else False
              else
                if n < 355 then
                  if n < 354 then
                    if n = 353 then RecipSix.hit D 5 3 4 else False
                  else
                    if n = 354 then RecipSix.hit D 5 4 0 else False
                else
                  if n < 356 then
                    if n = 355 then RecipSix.hit D 5 4 1 else False
                  else
                    if n = 356 then RecipSix.hit D 5 4 2 else False
          else
            if n < 364 then
              if n < 360 then
                if n < 358 then
                  if n = 357 then RecipSix.hit D 5 4 3 else False
                else
                  if n < 359 then
                    if n = 358 then RecipSix.hit D 5 4 4 else False
                  else
                    if n = 359 then RecipSix.hit D 5 6 0 else False
              else
                if n < 362 then
                  if n < 361 then
                    if n = 360 then RecipSix.hit D 5 6 1 else False
                  else
                    if n = 361 then RecipSix.hit D 5 6 2 else False
                else
                  if n < 363 then
                    if n = 362 then RecipSix.hit D 5 6 3 else False
                  else
                    if n = 363 then RecipSix.hit D 5 6 4 else False
            else
              if n < 367 then
                if n < 365 then
                  if n = 364 then RecipSix.hit D 5 7 0 else False
                else
                  if n < 366 then
                    if n = 365 then RecipSix.hit D 5 7 1 else False
                  else
                    if n = 366 then RecipSix.hit D 5 7 2 else False
              else
                if n < 369 then
                  if n < 368 then
                    if n = 367 then RecipSix.hit D 5 7 3 else False
                  else
                    if n = 368 then RecipSix.hit D 5 7 4 else False
                else
                  if n < 370 then
                    if n = 369 then 0∈D.ownMiss 6 else False
                  else
                    if n = 370 then 1∈D.ownMiss 6 else False
        else
          if n < 385 then
            if n < 378 then
              if n < 374 then
                if n < 372 then
                  if n = 371 then 2∈D.ownMiss 6 else False
                else
                  if n < 373 then
                    if n = 372 then 3∈D.ownMiss 6 else False
                  else
                    if n = 373 then 4∈D.ownMiss 6 else False
              else
                if n < 376 then
                  if n < 375 then
                    if n = 374 then 5∈D.ownMiss 6 else False
                  else
                    if n = 375 then 6∈D.ownMiss 6 else False
                else
                  if n < 377 then
                    if n = 376 then 7∈D.ownMiss 6 else False
                  else
                    if n = 377 then RecipSix.hit D 6 0 0 else False
            else
              if n < 381 then
                if n < 379 then
                  if n = 378 then RecipSix.hit D 6 0 1 else False
                else
                  if n < 380 then
                    if n = 379 then RecipSix.hit D 6 0 2 else False
                  else
                    if n = 380 then RecipSix.hit D 6 0 3 else False
              else
                if n < 383 then
                  if n < 382 then
                    if n = 381 then RecipSix.hit D 6 0 4 else False
                  else
                    if n = 382 then RecipSix.hit D 6 1 0 else False
                else
                  if n < 384 then
                    if n = 383 then RecipSix.hit D 6 1 1 else False
                  else
                    if n = 384 then RecipSix.hit D 6 1 2 else False
          else
            if n < 392 then
              if n < 388 then
                if n < 386 then
                  if n = 385 then RecipSix.hit D 6 1 3 else False
                else
                  if n < 387 then
                    if n = 386 then RecipSix.hit D 6 1 4 else False
                  else
                    if n = 387 then RecipSix.hit D 6 2 0 else False
              else
                if n < 390 then
                  if n < 389 then
                    if n = 388 then RecipSix.hit D 6 2 1 else False
                  else
                    if n = 389 then RecipSix.hit D 6 2 2 else False
                else
                  if n < 391 then
                    if n = 390 then RecipSix.hit D 6 2 3 else False
                  else
                    if n = 391 then RecipSix.hit D 6 2 4 else False
            else
              if n < 396 then
                if n < 394 then
                  if n < 393 then
                    if n = 392 then RecipSix.hit D 6 3 0 else False
                  else
                    if n = 393 then RecipSix.hit D 6 3 1 else False
                else
                  if n < 395 then
                    if n = 394 then RecipSix.hit D 6 3 2 else False
                  else
                    if n = 395 then RecipSix.hit D 6 3 3 else False
              else
                if n < 398 then
                  if n < 397 then
                    if n = 396 then RecipSix.hit D 6 3 4 else False
                  else
                    if n = 397 then RecipSix.hit D 6 4 0 else False
                else
                  if n < 399 then
                    if n = 398 then RecipSix.hit D 6 4 1 else False
                  else
                    if n = 399 then RecipSix.hit D 6 4 2 else False
      else
        if n < 429 then
          if n < 414 then
            if n < 407 then
              if n < 403 then
                if n < 401 then
                  if n = 400 then RecipSix.hit D 6 4 3 else False
                else
                  if n < 402 then
                    if n = 401 then RecipSix.hit D 6 4 4 else False
                  else
                    if n = 402 then RecipSix.hit D 6 5 0 else False
              else
                if n < 405 then
                  if n < 404 then
                    if n = 403 then RecipSix.hit D 6 5 1 else False
                  else
                    if n = 404 then RecipSix.hit D 6 5 2 else False
                else
                  if n < 406 then
                    if n = 405 then RecipSix.hit D 6 5 3 else False
                  else
                    if n = 406 then RecipSix.hit D 6 5 4 else False
            else
              if n < 410 then
                if n < 408 then
                  if n = 407 then RecipSix.hit D 6 7 0 else False
                else
                  if n < 409 then
                    if n = 408 then RecipSix.hit D 6 7 1 else False
                  else
                    if n = 409 then RecipSix.hit D 6 7 2 else False
              else
                if n < 412 then
                  if n < 411 then
                    if n = 410 then RecipSix.hit D 6 7 3 else False
                  else
                    if n = 411 then RecipSix.hit D 6 7 4 else False
                else
                  if n < 413 then
                    if n = 412 then 0∈D.ownMiss 7 else False
                  else
                    if n = 413 then 1∈D.ownMiss 7 else False
          else
            if n < 421 then
              if n < 417 then
                if n < 415 then
                  if n = 414 then 2∈D.ownMiss 7 else False
                else
                  if n < 416 then
                    if n = 415 then 3∈D.ownMiss 7 else False
                  else
                    if n = 416 then 4∈D.ownMiss 7 else False
              else
                if n < 419 then
                  if n < 418 then
                    if n = 417 then 5∈D.ownMiss 7 else False
                  else
                    if n = 418 then 6∈D.ownMiss 7 else False
                else
                  if n < 420 then
                    if n = 419 then 7∈D.ownMiss 7 else False
                  else
                    if n = 420 then RecipSix.hit D 7 0 0 else False
            else
              if n < 425 then
                if n < 423 then
                  if n < 422 then
                    if n = 421 then RecipSix.hit D 7 0 1 else False
                  else
                    if n = 422 then RecipSix.hit D 7 0 2 else False
                else
                  if n < 424 then
                    if n = 423 then RecipSix.hit D 7 0 3 else False
                  else
                    if n = 424 then RecipSix.hit D 7 0 4 else False
              else
                if n < 427 then
                  if n < 426 then
                    if n = 425 then RecipSix.hit D 7 1 0 else False
                  else
                    if n = 426 then RecipSix.hit D 7 1 1 else False
                else
                  if n < 428 then
                    if n = 427 then RecipSix.hit D 7 1 2 else False
                  else
                    if n = 428 then RecipSix.hit D 7 1 3 else False
        else
          if n < 443 then
            if n < 436 then
              if n < 432 then
                if n < 430 then
                  if n = 429 then RecipSix.hit D 7 1 4 else False
                else
                  if n < 431 then
                    if n = 430 then RecipSix.hit D 7 2 0 else False
                  else
                    if n = 431 then RecipSix.hit D 7 2 1 else False
              else
                if n < 434 then
                  if n < 433 then
                    if n = 432 then RecipSix.hit D 7 2 2 else False
                  else
                    if n = 433 then RecipSix.hit D 7 2 3 else False
                else
                  if n < 435 then
                    if n = 434 then RecipSix.hit D 7 2 4 else False
                  else
                    if n = 435 then RecipSix.hit D 7 3 0 else False
            else
              if n < 439 then
                if n < 437 then
                  if n = 436 then RecipSix.hit D 7 3 1 else False
                else
                  if n < 438 then
                    if n = 437 then RecipSix.hit D 7 3 2 else False
                  else
                    if n = 438 then RecipSix.hit D 7 3 3 else False
              else
                if n < 441 then
                  if n < 440 then
                    if n = 439 then RecipSix.hit D 7 3 4 else False
                  else
                    if n = 440 then RecipSix.hit D 7 4 0 else False
                else
                  if n < 442 then
                    if n = 441 then RecipSix.hit D 7 4 1 else False
                  else
                    if n = 442 then RecipSix.hit D 7 4 2 else False
          else
            if n < 450 then
              if n < 446 then
                if n < 444 then
                  if n = 443 then RecipSix.hit D 7 4 3 else False
                else
                  if n < 445 then
                    if n = 444 then RecipSix.hit D 7 4 4 else False
                  else
                    if n = 445 then RecipSix.hit D 7 5 0 else False
              else
                if n < 448 then
                  if n < 447 then
                    if n = 446 then RecipSix.hit D 7 5 1 else False
                  else
                    if n = 447 then RecipSix.hit D 7 5 2 else False
                else
                  if n < 449 then
                    if n = 448 then RecipSix.hit D 7 5 3 else False
                  else
                    if n = 449 then RecipSix.hit D 7 5 4 else False
            else
              if n < 454 then
                if n < 452 then
                  if n < 451 then
                    if n = 450 then RecipSix.hit D 7 6 0 else False
                  else
                    if n = 451 then RecipSix.hit D 7 6 1 else False
                else
                  if n < 453 then
                    if n = 452 then RecipSix.hit D 7 6 2 else False
                  else
                    if n = 453 then RecipSix.hit D 7 6 3 else False
              else
                if n < 456 then
                  if n < 455 then
                    if n = 454 then RecipSix.hit D 7 6 4 else False
                  else
                    if n = 455 then D.miss 3⊆D.adj 6 else False
                else
                  if n < 457 then
                    if n = 456 then D.miss 3⊆D.adj 7 else False
                  else
                    if n = 457 then D.miss 3⊆D.adj 8 else False
theorem cutPPPPP {P0 P1 P2 P3 P4 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → P6 → P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ ¬ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPNNPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → P4 → P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ ¬ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → P4 → P5 → P6 → ¬ P7 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ ¬ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNP {P0 P1 P2 P3 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → ¬ P3 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ P3 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : ¬ P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → ¬ P4 → ¬ P5 → P6 → P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ ¬ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → P4 → ¬ P5 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPNNNN {P0 P1 P2 P3 P4 : Prop} (bad : ¬ P0 → P1 → P2 → P3 → P4 → False) : P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr z)))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNP {P0 P1 P2 : Prop} (bad : P0 → P1 → ¬ P2 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → P6 → P7 → P8 → ¬ P9 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ ¬ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → P4 → ¬ P5 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → P4 → P5 → P6 → ¬ P7 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ ¬ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNN {P0 P1 P2 : Prop} (bad : P0 → P1 → P2 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr z)))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNP {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → ¬ P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : ¬ P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : P0 → P1 → P2 → P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : P0 → P1 → P2 → P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : P0 → P1 → P2 → P3 → P4 → ¬ P5 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNNN {P0 P1 P2 P3 P4 P5 : Prop} (bad : P0 → P1 → P2 → P3 → P4 → P5 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 ∨ ¬ P5 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (if a5 : P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

end Cached8101.RX611Trace
