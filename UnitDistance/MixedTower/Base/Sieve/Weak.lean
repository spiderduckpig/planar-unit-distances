module

public import UnitDistance.MixedTower.Base.Sieve.Checks

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

/-!
# Nonsquare witnesses over the quadratic fields of size below 16,000,000
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Checks
open UnitDistance.MixedTower.Sieve

def Weak (p : ℕ) : Prop :=
  ∃ t, ∃ i r u v : Q p t, Frame i r u v ∧
    ∃ j, power (rad j i r u v) (p^2/2) 23 = -1

def block0 : List ℕ := [11,17,19,23,31,43,47,53,59,61]

private theorem weak0 (p : ℕ) (hp : p ∈ block0) : Weak p := by
  simp only [block0,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,4⟩,⟨2,0⟩,⟨5,0⟩,⟨0,7⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨4,0⟩,⟨7,0⟩,⟨0,3⟩,⟨0,15⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,3⟩,⟨0,6⟩,⟨4,9⟩,⟨15,9⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,3⟩,⟨0,7⟩,⟨7,6⟩,⟨16,6⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,14⟩,⟨0,6⟩,⟨1,5⟩,⟨30,5⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,8⟩,⟨12,0⟩,⟨19,0⟩,⟨0,31⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,13⟩,⟨0,12⟩,⟨45,11⟩,⟨2,11⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨23,0⟩,⟨11,0⟩,⟨0,3⟩,⟨0,47⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,18⟩,⟨29,0⟩,⟨0,7⟩,⟨13,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨11,0⟩,⟨25,0⟩,⟨0,9⟩,⟨0,56⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block1 : List ℕ := [67,71,79,83,103,107,109,127,131,139]

private theorem weak1 (p : ℕ) (hp : p ∈ block1) : Weak p := by
  simp only [block1,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,10⟩,⟨22,0⟩,⟨0,11⟩,⟨60,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨7,⟨0,9⟩,⟨21,0⟩,⟨0,15⟩,⟨52,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,37⟩,⟨0,20⟩,⟨45,29⟩,⟨34,29⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,37⟩,⟨0,7⟩,⟨54,10⟩,⟨54,73⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,31⟩,⟨18,0⟩,⟨40,0⟩,⟨0,47⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,38⟩,⟨0,32⟩,⟨73,51⟩,⟨73,56⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨33,0⟩,⟨48,0⟩,⟨0,16⟩,⟨0,94⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,13⟩,⟨53,0⟩,⟨0,10⟩,⟨67,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,14⟩,⟨43,0⟩,⟨0,52⟩,⟨70,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,25⟩,⟨0,63⟩,⟨62,33⟩,⟨62,106⟩,
      by constructor <;> decide +kernel,6,by decide +kernel⟩

def block2 : List ℕ := [151,163,167,179,181,191,199,211,223,227]

private theorem weak2 (p : ℕ) (hp : p ∈ block2) : Weak p := by
  simp only [block2,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,⟨0,72⟩,⟨0,55⟩,⟨10,33⟩,⟨10,118⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,9⟩,⟨34,0⟩,⟨0,54⟩,⟨17,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,10⟩,⟨0,62⟩,⟨93,4⟩,⟨74,4⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,39⟩,⟨33,0⟩,⟨21,0⟩,⟨0,56⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨19,0⟩,⟨14,0⟩,⟨0,4⟩,⟨0,145⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨0,49⟩,⟨46,0⟩,⟨62,0⟩,⟨0,183⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,71⟩,⟨0,76⟩,⟨153,42⟩,⟨153,157⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨2,⟨0,59⟩,⟨0,18⟩,⟨188,32⟩,⟨23,32⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,48⟩,⟨98,0⟩,⟨38,0⟩,⟨0,31⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,106⟩,⟨0,11⟩,⟨66,1⟩,⟨161,1⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩

def block3 : List ℕ := [233,239,251,263,271,283,307,311,317,331]

private theorem weak3 (p : ℕ) (hp : p ∈ block3) : Weak p := by
  simp only [block3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,⟨89,0⟩,⟨99,0⟩,⟨0,90⟩,⟨0,28⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨0,89⟩,⟨60,0⟩,⟨54,0⟩,⟨0,217⟩,
      by constructor <;> decide +kernel,6,by decide +kernel⟩
  · exact ⟨2,⟨0,80⟩,⟨39,0⟩,⟨0,70⟩,⟨62,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨5,⟨0,47⟩,⟨0,23⟩,⟨133,92⟩,⟨130,92⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,19⟩,⟨0,33⟩,⟨26,91⟩,⟨26,180⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,78⟩,⟨79,0⟩,⟨12,0⟩,⟨0,267⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,54⟩,⟨130,0⟩,⟨101,0⟩,⟨0,169⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨11,⟨0,51⟩,⟨126,0⟩,⟨66,0⟩,⟨0,179⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨114,0⟩,⟨40,0⟩,⟨0,65⟩,⟨0,154⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,128⟩,⟨0,156⟩,⟨224,16⟩,⟨107,16⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block4 : List ℕ := [347,349,353,359,367,379,383,409,419,431]

private theorem weak4 (p : ℕ) (hp : p ∈ block4) : Weak p := by
  simp only [block4,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,120⟩,⟨0,135⟩,⟨236,124⟩,⟨111,124⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨136,0⟩,⟨109,0⟩,⟨0,159⟩,⟨0,74⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨42,0⟩,⟨108,0⟩,⟨0,163⟩,⟨0,17⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨0,88⟩,⟨71,0⟩,⟨0,118⟩,⟨98,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,178⟩,⟨105,0⟩,⟨122,0⟩,⟨0,243⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,60⟩,⟨0,24⟩,⟨151,139⟩,⟨228,139⟩,
      by constructor <;> decide +kernel,7,by decide +kernel⟩
  · exact ⟨5,⟨0,60⟩,⟨0,159⟩,⟨317,90⟩,⟨317,293⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨143,0⟩,⟨158,0⟩,⟨0,133⟩,⟨0,332⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,48⟩,⟨68,0⟩,⟨182,0⟩,⟨0,261⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨0,135⟩,⟨51,0⟩,⟨0,64⟩,⟨316,0⟩,
      by constructor <;> decide +kernel,6,by decide +kernel⟩

def block5 : List ℕ := [439,443,463,467,479,487,491,499,503,523]

private theorem weak5 (p : ℕ) (hp : p ∈ block5) : Weak p := by
  simp only [block5,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,⟨0,32⟩,⟨0,139⟩,⟨8,214⟩,⟨8,225⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨2,⟨0,211⟩,⟨0,142⟩,⟨231,113⟩,⟨231,330⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,140⟩,⟨101,0⟩,⟨0,96⟩,⟨384,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,63⟩,⟨0,107⟩,⟨413,40⟩,⟨54,40⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨13,⟨0,99⟩,⟨203,0⟩,⟨0,208⟩,⟨2,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,155⟩,⟨224,0⟩,⟨0,134⟩,⟨363,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,47⟩,⟨83,0⟩,⟨0,98⟩,⟨405,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,216⟩,⟨0,238⟩,⟨414,83⟩,⟨85,83⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,65⟩,⟨0,232⟩,⟨88,153⟩,⟨88,350⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,28⟩,⟨231,0⟩,⟨221,0⟩,⟨0,102⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩

def block6 : List ℕ := [541,547,557,563,571,587,599,601,607,617]

private theorem weak6 (p : ℕ) (hp : p ∈ block6) : Weak p := by
  simp only [block6,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨52,0⟩,⟨189,0⟩,⟨0,187⟩,⟨0,426⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,95⟩,⟨62,0⟩,⟨0,11⟩,⟨214,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨118,0⟩,⟨153,0⟩,⟨0,140⟩,⟨0,460⟩,
      by constructor <;> decide +kernel,8,by decide +kernel⟩
  · exact ⟨2,⟨0,151⟩,⟨0,17⟩,⟨417,61⟩,⟨146,61⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,209⟩,⟨0,100⟩,⟨509,64⟩,⟨62,64⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,190⟩,⟨0,202⟩,⟨237,124⟩,⟨237,463⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨0,37⟩,⟨227,0⟩,⟨210,0⟩,⟨0,197⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨7,⟨125,0⟩,⟨143,0⟩,⟨0,60⟩,⟨0,235⟩,
      by constructor <;> decide +kernel,8,by decide +kernel⟩
  · exact ⟨3,⟨0,62⟩,⟨135,0⟩,⟨213,0⟩,⟨0,571⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨194,0⟩,⟨218,0⟩,⟨0,154⟩,⟨0,507⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block7 : List ℕ := [619,631,643,647,653,659,661,677,683,691]

private theorem weak7 (p : ℕ) (hp : p ∈ block7) : Weak p := by
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,144⟩,⟨0,182⟩,⟨427,33⟩,⟨427,586⟩,
      by constructor <;> decide +kernel,6,by decide +kernel⟩
  · exact ⟨3,⟨0,29⟩,⟨0,219⟩,⟨68,75⟩,⟨68,556⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,103⟩,⟨119,0⟩,⟨46,0⟩,⟨0,394⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,250⟩,⟨0,122⟩,⟨358,190⟩,⟨358,457⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨149,0⟩,⟨253,0⟩,⟨0,88⟩,⟨0,112⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,291⟩,⟨63,0⟩,⟨64,0⟩,⟨0,396⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨106,0⟩,⟨26,0⟩,⟨0,192⟩,⟨0,414⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨26,0⟩,⟨37,0⟩,⟨0,113⟩,⟨0,534⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,32⟩,⟨0,132⟩,⟨83,26⟩,⟨83,657⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,270⟩,⟨0,110⟩,⟨358,191⟩,⟨358,500⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block8 : List ℕ := [719,727,739,743,751,769,773,787,811,823]

private theorem weak8 (p : ℕ) (hp : p ∈ block8) : Weak p := by
  simp only [block8,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,⟨0,14⟩,⟨206,0⟩,⟨162,0⟩,⟨0,586⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨3,⟨0,297⟩,⟨200,0⟩,⟨151,0⟩,⟨0,145⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,173⟩,⟨0,155⟩,⟨697,189⟩,⟨697,550⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,79⟩,⟨0,139⟩,⟨630,157⟩,⟨113,157⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,202⟩,⟨0,330⟩,⟨488,318⟩,⟨263,318⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨62,0⟩,⟨28,0⟩,⟨0,278⟩,⟨0,58⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨317,0⟩,⟨244,0⟩,⟨0,280⟩,⟨0,707⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,220⟩,⟨184,0⟩,⟨168,0⟩,⟨0,498⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,298⟩,⟨0,391⟩,⟨790,120⟩,⟨790,691⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,158⟩,⟨76,0⟩,⟨0,286⟩,⟨172,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩

def block9 : List ℕ := [827,829,839,857,859,863,883,887,907,911]

private theorem weak9 (p : ℕ) (hp : p ∈ block9) : Weak p := by
  simp only [block9,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,61⟩,⟨0,194⟩,⟨176,63⟩,⟨176,764⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨246,0⟩,⟨132,0⟩,⟨0,20⟩,⟨0,280⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨11,⟨0,354⟩,⟨316,0⟩,⟨0,130⟩,⟨271,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨207,0⟩,⟨300,0⟩,⟨0,129⟩,⟨0,23⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,148⟩,⟨0,36⟩,⟨65,413⟩,⟨794,413⟩,
      by constructor <;> decide +kernel,7,by decide +kernel⟩
  · exact ⟨5,⟨0,400⟩,⟨0,406⟩,⟨610,369⟩,⟨253,369⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,21⟩,⟨402,0⟩,⟨0,439⟩,⟨289,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,216⟩,⟨0,186⟩,⟨837,297⟩,⟨50,297⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,367⟩,⟨165,0⟩,⟨45,0⟩,⟨0,409⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨7,⟨0,343⟩,⟨113,0⟩,⟨393,0⟩,⟨0,428⟩,
      by constructor <;> decide +kernel,6,by decide +kernel⟩

def block10 : List ℕ := [919,947,967,971,977,983,991,1019,1031,1039]

private theorem weak10 (p : ℕ) (hp : p ∈ block10) : Weak p := by
  simp only [block10,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,⟨0,35⟩,⟨0,286⟩,⟨760,336⟩,⟨159,336⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,125⟩,⟨0,410⟩,⟨503,276⟩,⟨444,276⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,95⟩,⟨54,0⟩,⟨0,171⟩,⟨90,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,396⟩,⟨289,0⟩,⟨0,431⟩,⟨141,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨3,⟨252,0⟩,⟨70,0⟩,⟨0,114⟩,⟨0,309⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,170⟩,⟨0,104⟩,⟨285,354⟩,⟨698,354⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,406⟩,⟨0,63⟩,⟨533,129⟩,⟨533,862⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,389⟩,⟨228,0⟩,⟨0,183⟩,⟨886,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨7,⟨0,290⟩,⟨190,0⟩,⟨0,77⟩,⟨540,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,440⟩,⟨0,466⟩,⟨864,364⟩,⟨175,364⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block11 : List ℕ := [1051,1063,1087,1091,1103,1123,1129,1151,1163,1171]

private theorem weak11 (p : ℕ) (hp : p ∈ block11) : Weak p := by
  simp only [block11,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,325⟩,⟨0,412⟩,⟨264,296⟩,⟨787,296⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,229⟩,⟨503,0⟩,⟨426,0⟩,⟨0,639⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,534⟩,⟨333,0⟩,⟨0,497⟩,⟨695,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,529⟩,⟨81,0⟩,⟨0,378⟩,⟨418,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨5,⟨0,21⟩,⟨0,47⟩,⟨1065,457⟩,⟨38,457⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,435⟩,⟨517,0⟩,⟨0,223⟩,⟨991,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨11,⟨168,0⟩,⟨273,0⟩,⟨0,341⟩,⟨0,378⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨13,⟨0,298⟩,⟨127,0⟩,⟨0,121⟩,⟨301,0⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨2,⟨0,276⟩,⟨0,444⟩,⟨1100,290⟩,⟨63,290⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,139⟩,⟨0,42⟩,⟨236,140⟩,⟨935,140⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩

def block12 : List ℕ := [1187,1201,1223,1231,1259,1279,1283,1291,1303,1307]

private theorem weak12 (p : ℕ) (hp : p ∈ block12) : Weak p := by
  simp only [block12,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,252⟩,⟨0,174⟩,⟨987,66⟩,⟨200,66⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨11,⟨49,0⟩,⟨521,0⟩,⟨0,30⟩,⟨0,243⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨5,⟨0,574⟩,⟨0,116⟩,⟨161,255⟩,⟨1062,255⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,326⟩,⟨0,539⟩,⟨320,264⟩,⟨911,264⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,428⟩,⟨87,0⟩,⟨33,0⟩,⟨0,1096⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,90⟩,⟨0,80⟩,⟨398,284⟩,⟨398,995⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,84⟩,⟨0,305⟩,⟨28,157⟩,⟨1255,157⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,44⟩,⟨0,362⟩,⟨476,547⟩,⟨815,547⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,498⟩,⟨620,0⟩,⟨236,0⟩,⟨0,38⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,193⟩,⟨0,517⟩,⟨828,411⟩,⟨828,896⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩

def block13 : List ℕ := [1319,1321,1327,1367,1373,1399,1423,1427,1439,1447]

private theorem weak13 (p : ℕ) (hp : p ∈ block13) : Weak p := by
  simp only [block13,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨13,⟨0,125⟩,⟨552,0⟩,⟨0,309⟩,⟨4,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨7,⟨257,0⟩,⟨115,0⟩,⟨0,332⟩,⟨0,606⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,653⟩,⟨544,0⟩,⟨109,0⟩,⟨0,975⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,534⟩,⟨0,284⟩,⟨1309,442⟩,⟨58,442⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨668,0⟩,⟨580,0⟩,⟨0,174⟩,⟨0,594⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,206⟩,⟨0,479⟩,⟨938,364⟩,⟨938,1035⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,429⟩,⟨381,0⟩,⟨132,0⟩,⟨0,513⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,605⟩,⟨0,187⟩,⟨738,570⟩,⟨689,570⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨0,269⟩,⟨93,0⟩,⟨341,0⟩,⟨0,1005⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,495⟩,⟨66,0⟩,⟨0,250⟩,⟨1376,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩

def block14 : List ℕ := [1451,1459,1471,1483,1487,1489,1499,1511,1523,1531]

private theorem weak14 (p : ℕ) (hp : p ∈ block14) : Weak p := by
  simp only [block14,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,268⟩,⟨436,0⟩,⟨0,58⟩,⟨440,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,27⟩,⟨0,433⟩,⟨1031,328⟩,⟨1031,1131⟩,
      by constructor <;> decide +kernel,6,by decide +kernel⟩
  · exact ⟨3,⟨0,658⟩,⟨0,516⟩,⟨927,189⟩,⟨927,1282⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,302⟩,⟨434,0⟩,⟨287,0⟩,⟨0,936⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,277⟩,⟨0,453⟩,⟨1155,377⟩,⟨332,377⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨7,⟨225,0⟩,⟨656,0⟩,⟨0,180⟩,⟨0,1415⟩,
      by constructor <;> decide +kernel,10,by decide +kernel⟩
  · exact ⟨2,⟨0,358⟩,⟨150,0⟩,⟨534,0⟩,⟨0,268⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨11,⟨0,203⟩,⟨230,0⟩,⟨0,513⟩,⟨653,0⟩,
      by constructor <;> decide +kernel,6,by decide +kernel⟩
  · exact ⟨2,⟨0,742⟩,⟨0,681⟩,⟨1080,283⟩,⟨1080,1240⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,83⟩,⟨0,48⟩,⟨725,163⟩,⟨725,1368⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block15 : List ℕ := [1543,1549,1553,1559,1567,1571,1579,1583,1607,1609]

private theorem weak15 (p : ℕ) (hp : p ∈ block15) : Weak p := by
  simp only [block15,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,⟨0,60⟩,⟨104,0⟩,⟨722,0⟩,⟨0,744⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨88,0⟩,⟨558,0⟩,⟨0,633⟩,⟨0,711⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨339,0⟩,⟨633,0⟩,⟨0,659⟩,⟨0,870⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨17,⟨0,327⟩,⟨282,0⟩,⟨0,268⟩,⟨881,0⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨3,⟨0,357⟩,⟨749,0⟩,⟨0,38⟩,⟨1440,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,161⟩,⟨334,0⟩,⟨725,0⟩,⟨0,99⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,146⟩,⟨0,256⟩,⟨1349,570⟩,⟨230,570⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,256⟩,⟨0,757⟩,⟨918,574⟩,⟨665,574⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,394⟩,⟨0,737⟩,⟨1448,427⟩,⟨1448,1180⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨7,⟨523,0⟩,⟨413,0⟩,⟨0,762⟩,⟨0,1002⟩,
      by constructor <;> decide +kernel,10,by decide +kernel⟩

def block16 : List ℕ := [1613,1619,1621,1627,1637,1663,1667,1699,1723,1733]

private theorem weak16 (p : ℕ) (hp : p ∈ block16) : Weak p := by
  simp only [block16,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨127,0⟩,⟨593,0⟩,⟨0,569⟩,⟨0,937⟩,
      by constructor <;> decide +kernel,8,by decide +kernel⟩
  · exact ⟨2,⟨0,581⟩,⟨590,0⟩,⟨0,174⟩,⟨1109,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨166,0⟩,⟨790,0⟩,⟨0,623⟩,⟨0,118⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,753⟩,⟨760,0⟩,⟨0,300⟩,⟨191,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨316,0⟩,⟨735,0⟩,⟨0,415⟩,⟨0,1017⟩,
      by constructor <;> decide +kernel,8,by decide +kernel⟩
  · exact ⟨3,⟨0,342⟩,⟨443,0⟩,⟨521,0⟩,⟨0,633⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,50⟩,⟨0,29⟩,⟨394,432⟩,⟨394,1235⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,290⟩,⟨0,235⟩,⟨758,96⟩,⟨941,96⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,534⟩,⟨72,0⟩,⟨450,0⟩,⟨0,532⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨410,0⟩,⟨59,0⟩,⟨0,194⟩,⟨0,1125⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩

def block17 : List ℕ := [1747,1759,1783,1787,1789,1801,1811,1823,1831,1847]

private theorem weak17 (p : ℕ) (hp : p ∈ block17) : Weak p := by
  simp only [block17,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,615⟩,⟨310,0⟩,⟨0,676⟩,⟨200,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,339⟩,⟨0,42⟩,⟨1398,355⟩,⟨361,355⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,129⟩,⟨753,0⟩,⟨0,731⟩,⟨84,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,661⟩,⟨0,606⟩,⟨683,560⟩,⟨1104,560⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨724,0⟩,⟨873,0⟩,⟨0,738⟩,⟨0,1721⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨11,⟨824,0⟩,⟨615,0⟩,⟨0,289⟩,⟨0,1694⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨2,⟨0,714⟩,⟨823,0⟩,⟨0,771⟩,⟨405,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨5,⟨0,27⟩,⟨0,717⟩,⟨1562,675⟩,⟨261,675⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,162⟩,⟨0,274⟩,⟨276,404⟩,⟨276,1427⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨5,⟨0,260⟩,⟨0,636⟩,⟨434,162⟩,⟨434,1685⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block18 : List ℕ := [1867,1871,1877,1907,1913,1931,1951,1979,1987,1997]

private theorem weak18 (p : ℕ) (hp : p ∈ block18) : Weak p := by
  simp only [block18,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,304⟩,⟨690,0⟩,⟨0,206⟩,⟨1079,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨7,⟨0,292⟩,⟨781,0⟩,⟨315,0⟩,⟨0,1869⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨2,⟨137,0⟩,⟨814,0⟩,⟨0,628⟩,⟨0,96⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,888⟩,⟨0,31⟩,⟨236,825⟩,⟨1671,825⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨712,0⟩,⟨433,0⟩,⟨0,115⟩,⟨0,1899⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,654⟩,⟨260,0⟩,⟨345,0⟩,⟨0,723⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,51⟩,⟨0,293⟩,⟨749,31⟩,⟨1202,31⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,514⟩,⟨709,0⟩,⟨463,0⟩,⟨0,331⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,258⟩,⟨118,0⟩,⟨97,0⟩,⟨0,368⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨412,0⟩,⟨100,0⟩,⟨0,515⟩,⟨0,120⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩

def block19 : List ℕ := [2003,2011,2027,2039,2063,2083,2087,2099,2111,2131]

private theorem weak19 (p : ℕ) (hp : p ∈ block19) : Weak p := by
  simp only [block19,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,226⟩,⟨0,567⟩,⟨1518,216⟩,⟨1518,1787⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,561⟩,⟨0,714⟩,⟨852,90⟩,⟨1159,90⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,991⟩,⟨0,750⟩,⟨1462,871⟩,⟨565,871⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨0,514⟩,⟨169,0⟩,⟨742,0⟩,⟨0,637⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨5,⟨0,778⟩,⟨0,369⟩,⟨93,290⟩,⟨93,1773⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,501⟩,⟨981,0⟩,⟨0,654⟩,⟨1213,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,634⟩,⟨0,618⟩,⟨689,696⟩,⟨1398,696⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,431⟩,⟨152,0⟩,⟨0,91⟩,⟨153,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨7,⟨0,240⟩,⟨879,0⟩,⟨592,0⟩,⟨0,1012⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨2,⟨0,780⟩,⟨0,347⟩,⟨1458,931⟩,⟨1458,1200⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block20 : List ℕ := [2143,2153,2179,2203,2207,2237,2239,2243,2251,2267]

private theorem weak20 (p : ℕ) (hp : p ∈ block20) : Weak p := by
  simp only [block20,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,⟨0,233⟩,⟨882,0⟩,⟨702,0⟩,⟨0,54⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨232,0⟩,⟨605,0⟩,⟨0,927⟩,⟨0,1891⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,33⟩,⟨0,1066⟩,⟨1168,595⟩,⟨1011,595⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,434⟩,⟨837,0⟩,⟨0,131⟩,⟨1424,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,610⟩,⟨0,428⟩,⟨931,676⟩,⟨931,1531⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨1021,0⟩,⟨67,0⟩,⟨0,557⟩,⟨0,2118⟩,
      by constructor <;> decide +kernel,8,by decide +kernel⟩
  · exact ⟨3,⟨0,197⟩,⟨0,1041⟩,⟨1721,887⟩,⟨518,887⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,58⟩,⟨0,146⟩,⟨1675,962⟩,⟨1675,1281⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,912⟩,⟨0,478⟩,⟨912,92⟩,⟨912,2159⟩,
      by constructor <;> decide +kernel,6,by decide +kernel⟩
  · exact ⟨2,⟨0,101⟩,⟨0,345⟩,⟨1314,809⟩,⟨1314,1458⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block21 : List ℕ := [2273,2287,2297,2311,2333,2339,2347,2351,2371,2383]

private theorem weak21 (p : ℕ) (hp : p ∈ block21) : Weak p := by
  simp only [block21,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,⟨290,0⟩,⟨309,0⟩,⟨0,386⟩,⟨0,1033⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,226⟩,⟨483,0⟩,⟨0,134⟩,⟨1215,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨3,⟨365,0⟩,⟨974,0⟩,⟨0,417⟩,⟨0,825⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,182⟩,⟨0,215⟩,⟨2284,209⟩,⟨27,209⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨108,0⟩,⟨919,0⟩,⟨0,236⟩,⟨0,1481⟩,
      by constructor <;> decide +kernel,8,by decide +kernel⟩
  · exact ⟨2,⟨0,141⟩,⟨181,0⟩,⟨0,1106⟩,⟨194,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,178⟩,⟨84,0⟩,⟨0,949⟩,⟨532,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨13,⟨0,790⟩,⟨1095,0⟩,⟨0,696⟩,⟨1479,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,656⟩,⟨0,1161⟩,⟨1124,812⟩,⟨1247,812⟩,
      by constructor <;> decide +kernel,7,by decide +kernel⟩
  · exact ⟨3,⟨0,853⟩,⟨229,0⟩,⟨0,894⟩,⟨1831,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩

def block22 : List ℕ := [2389,2393,2399,2411,2423,2447,2459,2467,2477,2503]

private theorem weak22 (p : ℕ) (hp : p ∈ block22) : Weak p := by
  simp only [block22,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨285,0⟩,⟨848,0⟩,⟨0,399⟩,⟨0,226⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨971,0⟩,⟨761,0⟩,⟨0,413⟩,⟨0,1569⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨11,⟨0,608⟩,⟨703,0⟩,⟨881,0⟩,⟨0,1175⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,624⟩,⟨515,0⟩,⟨0,1062⟩,⟨2052,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨5,⟨0,1033⟩,⟨0,251⟩,⟨1535,866⟩,⟨888,866⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,219⟩,⟨0,689⟩,⟨1696,1073⟩,⟨1696,1374⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,808⟩,⟨959,0⟩,⟨517,0⟩,⟨0,444⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,1159⟩,⟨233,0⟩,⟨254,0⟩,⟨0,1315⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨915,0⟩,⟨510,0⟩,⟨0,436⟩,⟨0,1952⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,851⟩,⟨1208,0⟩,⟨765,0⟩,⟨0,2402⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block23 : List ℕ := [2521,2531,2539,2543,2551,2579,2591,2647,2657,2659]

private theorem weak23 (p : ℕ) (hp : p ∈ block23) : Weak p := by
  simp only [block23,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,⟨71,0⟩,⟨938,0⟩,⟨0,298⟩,⟨0,547⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,1121⟩,⟨1168,0⟩,⟨0,470⟩,⟨2143,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,269⟩,⟨0,432⟩,⟨1835,1035⟩,⟨704,1035⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨5,⟨0,1182⟩,⟨0,557⟩,⟨2487,1121⟩,⟨2487,1422⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,884⟩,⟨0,272⟩,⟨2394,1062⟩,⟨2394,1489⟩,
      by constructor <;> decide +kernel,9,by decide +kernel⟩
  · exact ⟨2,⟨0,728⟩,⟨554,0⟩,⟨895,0⟩,⟨0,1787⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨0,974⟩,⟨1211,0⟩,⟨0,928⟩,⟨2512,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,1006⟩,⟨696,0⟩,⟨564,0⟩,⟨0,2429⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨163,0⟩,⟨73,0⟩,⟨0,686⟩,⟨0,486⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,622⟩,⟨0,1149⟩,⟨1732,1051⟩,⟨927,1051⟩,
      by constructor <;> decide +kernel,7,by decide +kernel⟩

def block24 : List ℕ := [2663,2671,2683,2687,2689,2693,2699,2707,2711,2719]

private theorem weak24 (p : ℕ) (hp : p ∈ block24) : Weak p := by
  simp only [block24,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨5,⟨0,454⟩,⟨0,73⟩,⟨1763,1260⟩,⟨900,1260⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,363⟩,⟨0,1137⟩,⟨1281,806⟩,⟨1281,1865⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,844⟩,⟨424,0⟩,⟨0,35⟩,⟨1467,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,184⟩,⟨0,953⟩,⟨2674,1007⟩,⟨13,1007⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨13,⟨1142,0⟩,⟨52,0⟩,⟨0,571⟩,⟨0,24⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨859,0⟩,⟨214,0⟩,⟨0,187⟩,⟨0,2281⟩,
      by constructor <;> decide +kernel,8,by decide +kernel⟩
  · exact ⟨2,⟨0,582⟩,⟨718,0⟩,⟨1194,0⟩,⟨0,955⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,943⟩,⟨285,0⟩,⟨1083,0⟩,⟨0,602⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨7,⟨0,782⟩,⟨568,0⟩,⟨388,0⟩,⟨0,2540⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,969⟩,⟨0,1273⟩,⟨827,315⟩,⟨827,2404⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩

def block25 : List ℕ := [2731,2767,2791,2803,2819,2843,2851,2879,2887,2903]

private theorem weak25 (p : ℕ) (hp : p ∈ block25) : Weak p := by
  simp only [block25,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,64⟩,⟨0,279⟩,⟨1553,861⟩,⟨1553,1870⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,219⟩,⟨840,0⟩,⟨0,1235⟩,⟨1063,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨3,⟨0,61⟩,⟨0,569⟩,⟨789,68⟩,⟨2002,68⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,1232⟩,⟨724,0⟩,⟨18,0⟩,⟨0,1971⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,1257⟩,⟨1006,0⟩,⟨29,0⟩,⟨0,2696⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,390⟩,⟨0,734⟩,⟨2678,25⟩,⟨2678,2818⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,1047⟩,⟨0,771⟩,⟨1013,1378⟩,⟨1013,1473⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨7,⟨0,166⟩,⟨178,0⟩,⟨0,432⟩,⟨765,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,1428⟩,⟨686,0⟩,⟨598,0⟩,⟨0,1815⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,915⟩,⟨0,454⟩,⟨61,1282⟩,⟨2842,1282⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩

def block26 : List ℕ := [2927,2939,2963,2971,2999,3001,3011,3019,3023,3061]

private theorem weak26 (p : ℕ) (hp : p ∈ block26) : Weak p := by
  simp only [block26,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨5,⟨0,997⟩,⟨0,570⟩,⟨2727,861⟩,⟨2727,2066⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,115⟩,⟨210,0⟩,⟨440,0⟩,⟨0,1033⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,200⟩,⟨0,1276⟩,⟨1632,484⟩,⟨1632,2479⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,168⟩,⟨0,291⟩,⟨1078,404⟩,⟨1893,404⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨17,⟨0,1488⟩,⟨939,0⟩,⟨0,337⟩,⟨113,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨7,⟨1353,0⟩,⟨1019,0⟩,⟨0,1319⟩,⟨0,486⟩,
      by constructor <;> decide +kernel,8,by decide +kernel⟩
  · exact ⟨2,⟨0,729⟩,⟨834,0⟩,⟨579,0⟩,⟨0,342⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,1144⟩,⟨0,1083⟩,⟨2633,953⟩,⟨386,953⟩,
      by constructor <;> decide +kernel,7,by decide +kernel⟩
  · exact ⟨5,⟨0,493⟩,⟨0,850⟩,⟨1564,529⟩,⟨1564,2494⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨501,0⟩,⟨175,0⟩,⟨0,406⟩,⟨0,2778⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block27 : List ℕ := [3067,3079,3083,3119,3121,3137,3163,3167,3169,3187]

private theorem weak27 (p : ℕ) (hp : p ∈ block27) : Weak p := by
  simp only [block27,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,1219⟩,⟨96,0⟩,⟨0,120⟩,⟨472,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,662⟩,⟨0,111⟩,⟨932,1527⟩,⟨2147,1527⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,68⟩,⟨0,1427⟩,⟨1844,650⟩,⟨1844,2433⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨7,⟨0,1063⟩,⟨209,0⟩,⟨1454,0⟩,⟨0,1443⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨7,⟨79,0⟩,⟨56,0⟩,⟨0,118⟩,⟨0,2132⟩,
      by constructor <;> decide +kernel,10,by decide +kernel⟩
  · exact ⟨3,⟨56,0⟩,⟨363,0⟩,⟨0,966⟩,⟨0,703⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,284⟩,⟨1507,0⟩,⟨1375,0⟩,⟨0,1617⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨5,⟨0,987⟩,⟨0,960⟩,⟨2470,746⟩,⟨2470,2421⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨7,⟨1325,0⟩,⟨258,0⟩,⟨0,519⟩,⟨0,2661⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,174⟩,⟨772,0⟩,⟨1363,0⟩,⟨0,3008⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩

def block28 : List ℕ := [3191,3203,3229,3251,3259,3271,3299,3307,3319,3323]

private theorem weak28 (p : ℕ) (hp : p ∈ block28) : Weak p := by
  simp only [block28,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,⟨0,59⟩,⟨476,0⟩,⟨0,1475⟩,⟨2227,0⟩,
      by constructor <;> decide +kernel,6,by decide +kernel⟩
  · exact ⟨2,⟨0,165⟩,⟨0,717⟩,⟨2400,1291⟩,⟨2400,1912⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨839,0⟩,⟨1057,0⟩,⟨0,39⟩,⟨0,1446⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,1597⟩,⟨622,0⟩,⟨0,462⟩,⟨3157,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,1414⟩,⟨0,1337⟩,⟨1891,1009⟩,⟨1368,1009⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,1619⟩,⟨0,308⟩,⟨1664,237⟩,⟨1607,237⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,984⟩,⟨1213,0⟩,⟨0,981⟩,⟨109,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,307⟩,⟨315,0⟩,⟨714,0⟩,⟨0,3227⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,88⟩,⟨0,1087⟩,⟨1545,30⟩,⟨1545,3289⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,261⟩,⟨0,656⟩,⟨2741,1158⟩,⟨582,1158⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩

def block29 : List ℕ := [3331,3343,3347,3359,3371,3391,3407,3413,3463,3467]

private theorem weak29 (p : ℕ) (hp : p ∈ block29) : Weak p := by
  simp only [block29,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,982⟩,⟨0,1318⟩,⟨2140,1361⟩,⟨1191,1361⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,1279⟩,⟨689,0⟩,⟨0,566⟩,⟨1759,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,235⟩,⟨0,41⟩,⟨870,1316⟩,⟨870,2031⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨11,⟨0,415⟩,⟨896,0⟩,⟨696,0⟩,⟨0,97⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,1110⟩,⟨1573,0⟩,⟨0,268⟩,⟨1709,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨3,⟨0,760⟩,⟨0,1333⟩,⟨2531,1008⟩,⟨860,1008⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,1012⟩,⟨0,698⟩,⟨677,1526⟩,⟨2730,1526⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨1471,0⟩,⟨1586,0⟩,⟨0,1508⟩,⟨0,1232⟩,
      by constructor <;> decide +kernel,10,by decide +kernel⟩
  · exact ⟨3,⟨0,245⟩,⟨102,0⟩,⟨1195,0⟩,⟨0,2468⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,515⟩,⟨0,657⟩,⟨2738,123⟩,⟨2738,3344⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩

def block30 : List ℕ := [3491,3499,3511,3527,3529,3539,3541,3547,3559,3571]

private theorem weak30 (p : ℕ) (hp : p ∈ block30) : Weak p := by
  simp only [block30,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,796⟩,⟨196,0⟩,⟨0,1393⟩,⟨336,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨0,593⟩,⟨0,1365⟩,⟨1059,1445⟩,⟨1059,2054⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,666⟩,⟨0,265⟩,⟨1481,1625⟩,⟨1481,1886⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,46⟩,⟨0,1665⟩,⟨1677,700⟩,⟨1677,2827⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨13,⟨808,0⟩,⟨1315,0⟩,⟨0,460⟩,⟨0,1253⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,859⟩,⟨1445,0⟩,⟨0,494⟩,⟨3519,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨852,0⟩,⟨347,0⟩,⟨0,1115⟩,⟨0,3221⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,1343⟩,⟨1235,0⟩,⟨0,1017⟩,⟨676,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,957⟩,⟨0,382⟩,⟨2230,882⟩,⟨1329,882⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,778⟩,⟨0,250⟩,⟨1618,1590⟩,⟨1953,1590⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩

def block31 : List ℕ := [3583,3593,3607,3617,3623,3631,3643,3659,3671,3691]

private theorem weak31 (p : ℕ) (hp : p ∈ block31) : Weak p := by
  simp only [block31,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,⟨0,502⟩,⟨1288,0⟩,⟨0,1566⟩,⟨2735,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨3,⟨1153,0⟩,⟨526,0⟩,⟨0,650⟩,⟨0,126⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,933⟩,⟨1071,0⟩,⟨1006,0⟩,⟨0,3091⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨1234,0⟩,⟨248,0⟩,⟨0,68⟩,⟨0,1309⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,1276⟩,⟨0,489⟩,⟨1192,969⟩,⟨1192,2654⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨3,⟨0,1434⟩,⟨0,649⟩,⟨1354,1156⟩,⟨1354,2475⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,1420⟩,⟨505,0⟩,⟨0,867⟩,⟨1309,0⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨2,⟨0,717⟩,⟨432,0⟩,⟨0,821⟩,⟨1475,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨13,⟨0,1598⟩,⟨1148,0⟩,⟨0,172⟩,⟨68,0⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,1671⟩,⟨0,1815⟩,⟨875,371⟩,⟨2816,371⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block32 : List ℕ := [3719,3727,3739,3767,3779,3797,3803,3823,3833,3847]

private theorem weak32 (p : ℕ) (hp : p ∈ block32) : Weak p := by
  simp only [block32,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨7,⟨0,924⟩,⟨698,0⟩,⟨0,1639⟩,⟨257,0⟩,
      by constructor <;> decide +kernel,6,by decide +kernel⟩
  · exact ⟨3,⟨0,450⟩,⟨688,0⟩,⟨1238,0⟩,⟨0,3261⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,613⟩,⟨0,1115⟩,⟨1189,1405⟩,⟨2550,1405⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨5,⟨0,1651⟩,⟨0,1360⟩,⟨14,1121⟩,⟨3753,1121⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,835⟩,⟨518,0⟩,⟨0,937⟩,⟨1405,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨2,⟨742,0⟩,⟨354,0⟩,⟨0,836⟩,⟨0,3260⟩,
      by constructor <;> decide +kernel,10,by decide +kernel⟩
  · exact ⟨2,⟨0,1809⟩,⟨0,1042⟩,⟨1278,237⟩,⟨1278,3566⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,1759⟩,⟨1329,0⟩,⟨0,1888⟩,⟨1959,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨3,⟨361,0⟩,⟨1482,0⟩,⟨0,294⟩,⟨0,3306⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,1303⟩,⟨460,0⟩,⟨1896,0⟩,⟨0,1411⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def block33 : List ℕ := [3851,3863,3907,3911,3919,3923,3931,3943,3947,3967]

private theorem weak33 (p : ℕ) (hp : p ∈ block33) : Weak p := by
  simp only [block33,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,76⟩,⟨1587,0⟩,⟨0,1454⟩,⟨3835,0⟩,
      by constructor <;> decide +kernel,2,by decide +kernel⟩
  · exact ⟨5,⟨0,1050⟩,⟨0,751⟩,⟨1652,129⟩,⟨1652,3734⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,1208⟩,⟨679,0⟩,⟨110,0⟩,⟨0,2906⟩,
      by constructor <;> decide +kernel,4,by decide +kernel⟩
  · exact ⟨13,⟨0,417⟩,⟨370,0⟩,⟨406,0⟩,⟨0,1352⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,1833⟩,⟨0,140⟩,⟨3254,205⟩,⟨665,205⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨2,⟨0,1049⟩,⟨0,1709⟩,⟨1733,350⟩,⟨2190,350⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,133⟩,⟨0,1588⟩,⟨2120,138⟩,⟨1811,138⟩,
      by constructor <;> decide +kernel,5,by decide +kernel⟩
  · exact ⟨3,⟨0,757⟩,⟨514,0⟩,⟨1277,0⟩,⟨0,1615⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨2,⟨0,701⟩,⟨0,1494⟩,⟨581,1707⟩,⟨581,2240⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩
  · exact ⟨3,⟨0,730⟩,⟨345,0⟩,⟨1348,0⟩,⟨0,2956⟩,
      by constructor <;> decide +kernel,0,by decide +kernel⟩

def weakPrimes := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33

theorem weak_table (p : ℕ) (hp : p ∈ weakPrimes) : Weak p := by
  simp only [weakPrimes,List.mem_append,or_assoc] at hp
  rcases hp with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31|h32|h33
  · exact weak0 p h0
  · exact weak1 p h1
  · exact weak2 p h2
  · exact weak3 p h3
  · exact weak4 p h4
  · exact weak5 p h5
  · exact weak6 p h6
  · exact weak7 p h7
  · exact weak8 p h8
  · exact weak9 p h9
  · exact weak10 p h10
  · exact weak11 p h11
  · exact weak12 p h12
  · exact weak13 p h13
  · exact weak14 p h14
  · exact weak15 p h15
  · exact weak16 p h16
  · exact weak17 p h17
  · exact weak18 p h18
  · exact weak19 p h19
  · exact weak20 p h20
  · exact weak21 p h21
  · exact weak22 p h22
  · exact weak23 p h23
  · exact weak24 p h24
  · exact weak25 p h25
  · exact weak26 p h26
  · exact weak27 p h27
  · exact weak28 p h28
  · exact weak29 p h29
  · exact weak30 p h30
  · exact weak31 p h31
  · exact weak32 p h32
  · exact weak33 p h33

end UnitDistance.MixedTower.Base.Checks
