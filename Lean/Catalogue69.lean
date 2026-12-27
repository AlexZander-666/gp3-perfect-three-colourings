import Data69
import Sound69
import Case0
import Case1
import Case2
import Case3
import Case4
import Case5
import Case6
import Case7
import Case8
import Case9
import Case10
import Case11
import Case12
import Case13
import Case14
import Case15
import Case16
import Case17

namespace GP
structure Entry where
  matrix : Mat
  blocks : List Block
  bases : List Block
  period : Nat
  number : Nat

def phases (b : Block) : List Block :=
  (List.range b.length).map (fun i => b.drop i ++ b.take i)

def Certified (e : Entry) : Prop :=
  Match e.matrix e.blocks ∧ e.blocks = e.bases.flatMap phases ∧
  (∀ v ∈ e.blocks, v.length = e.period) ∧ e.blocks.length = e.number

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
def e0 : Entry := ⟨M0, words0, [], 1, 0⟩
theorem cert0 : Certified e0 := by
  refine ⟨sound finite0 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e1 : Entry := ⟨M1, words1, [], 1, 0⟩
theorem cert1 : Certified e1 := by
  refine ⟨sound finite1 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e2 : Entry := ⟨M2, words2, [], 1, 0⟩
theorem cert2 : Certified e2 := by
  refine ⟨sound finite2 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e3 : Entry := ⟨M3, words3, [[(0,1), (1,2), (1,2), (0,1)], [(1,1), (2,2), (1,1), (0,0)], [(1,0), (2,1), (2,1), (1,0)]], 4, 12⟩
theorem cert3 : Certified e3 := by
  refine ⟨sound finite3 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e4 : Entry := ⟨M4, words4, [], 1, 0⟩
theorem cert4 : Certified e4 := by
  refine ⟨sound finite4 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e5 : Entry := ⟨M5, words5, [], 1, 0⟩
theorem cert5 : Certified e5 := by
  refine ⟨sound finite5 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e6 : Entry := ⟨M6, words6, [], 1, 0⟩
theorem cert6 : Certified e6 := by
  refine ⟨sound finite6 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e7 : Entry := ⟨M7, words7, [], 1, 0⟩
theorem cert7 : Certified e7 := by
  refine ⟨sound finite7 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e8 : Entry := ⟨M8, words8, [], 1, 0⟩
theorem cert8 : Certified e8 := by
  refine ⟨sound finite8 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e9 : Entry := ⟨M9, words9, [], 1, 0⟩
theorem cert9 : Certified e9 := by
  refine ⟨sound finite9 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e10 : Entry := ⟨M10, words10, [[(0,1), (1,2), (2,2), (1,2), (0,1)], [(1,2), (2,1), (2,1), (1,2), (0,0)], [(2,1), (2,1), (1,0), (2,2), (1,0)]], 5, 15⟩
theorem cert10 : Certified e10 := by
  refine ⟨sound finite10 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e11 : Entry := ⟨M11, words11, [], 1, 0⟩
theorem cert11 : Certified e11 := by
  refine ⟨sound finite11 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e12 : Entry := ⟨M12, words12, [[(1,2), (2,2), (2,2), (1,2), (0,1)], [(2,2), (2,1), (2,1), (2,2), (1,0)]], 5, 10⟩
theorem cert12 : Certified e12 := by
  refine ⟨sound finite12 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e13 : Entry := ⟨M13, words13, [], 1, 0⟩
theorem cert13 : Certified e13 := by
  refine ⟨sound finite13 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e14 : Entry := ⟨M14, words14, [], 1, 0⟩
theorem cert14 : Certified e14 := by
  refine ⟨sound finite14 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e15 : Entry := ⟨M15, words15, [], 1, 0⟩
theorem cert15 : Certified e15 := by
  refine ⟨sound finite15 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e16 : Entry := ⟨M16, words16, [], 1, 0⟩
theorem cert16 : Certified e16 := by
  refine ⟨sound finite16 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def e17 : Entry := ⟨M17, words17, [[(1,2), (2,0), (2,1), (0,2)], [(2,2), (1,0), (2,2), (0,1)], [(2,1), (2,0), (1,2), (0,2)]], 4, 12⟩
theorem cert17 : Certified e17 := by
  refine ⟨sound finite17 (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel
def catalogue : List Entry := [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
theorem matrices : catalogue.map Entry.matrix = reps := rfl
theorem all_certified : ∀ e ∈ catalogue, Certified e := by
  intro e he
  simp only [catalogue, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
end GP
