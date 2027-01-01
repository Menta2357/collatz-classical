import Std
namespace Mer446

theorem letter {D K c : Nat} (cap : D+c≤K) :
    D*(K+1)^c ≤ (D+c)*K^c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have step : (D+c)*(K+1) ≤ (D+(c+1))*K := by
      rw [Nat.mul_succ,← Nat.add_assoc D c 1,Nat.succ_mul]
      omega
    rw [Nat.pow_succ,Nat.pow_succ K,← Nat.mul_assoc]
    calc
      _ ≤ (D+c)*K^c*(K+1) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = (D+c)*(K+1)*K^c := by ac_rfl
      _ ≤ _ := by rw [Nat.mul_comm (K^c) K,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ step

theorem bernoulli (K H : Nat) :
    (K+H)*K^H ≤ K*(K+1)^H := by
  induction H with
  | zero => simp
  | succ H ih =>
    have step : (K+(H+1))*K ≤ (K+H)*(K+1) := by
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.succ_mul]
      omega
    rw [Nat.pow_succ K,Nat.pow_succ (K+1)]
    calc
      _ = (K+(H+1))*K*K^H := by ac_rfl
      _ ≤ (K+H)*(K+1)*K^H := Nat.mul_le_mul_right _ step
      _ = (K+H)*K^H*(K+1) := by ac_rfl
      _ ≤ _ := by rw [← Nat.mul_assoc K]; exact Nat.mul_le_mul_right _ ih

def prod (D : Nat) : List Nat → Nat
  | [] => 1
  | c::cs => (D+c)*prod D cs

theorem letters {D K : Nat} (cs : List Nat) (cap : ∀ c ∈ cs, D+c≤K) :
    D^cs.length*(K+1)^cs.sum ≤ prod D cs*K^cs.sum := by
  induction cs with
  | nil => simp [prod]
  | cons c cs ih =>
    have both := Nat.mul_le_mul (letter (cap c (by simp))) (ih (fun v hv => cap v (by simp [hv])))
    rw [List.length_cons,List.sum_cons,prod,Nat.pow_succ D,Nat.pow_add,Nat.pow_add K]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = D*(K+1)^c*(D^cs.length*(K+1)^cs.sum)))
      (Nat.le_trans both (Nat.le_of_eq (by ac_rfl)))

theorem listBound {D K H : Nat} (pos : 0<K) (cs : List Nat)
    (cap : ∀ c ∈ cs, D+c≤K) (high : cs.length*H≤cs.sum) :
    (D*(K+H))^cs.length ≤ K^cs.length*prod D cs := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le high
  have up : (K+H)^cs.length*K^cs.sum ≤ K^cs.length*(K+1)^cs.sum := by
    have h := Nat.pow_le_pow_left (bernoulli K H) cs.length
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm H] at h
    rw [hd,Nat.pow_add K,Nat.pow_add (K+1),← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_of_mul_le_mul_right _ (show 0<K^cs.sum from Nat.pow_pos pos)
  rw [Nat.mul_pow,Nat.mul_assoc, Nat.mul_assoc (K^cs.length)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ up)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (letters cs cap))

theorem margin :
    (2^19+3072)*(2^19+60)+339968 = 2^19*(2^19+3072+61) := by decide

-- Repeated costs represent different letters. Prepend only alphabet entries.
def tally (xs : List Nat) : Nat → (List Nat → Nat) → Nat
  | 0, f => f []
  | n+1, f => (xs.map (fun c => tally xs n (fun cs => f (c::cs)))).sum

def tail (xs : List Nat) (n H : Nat) :=
  tally xs n (fun cs => if n*H≤cs.sum then 1 else 0)

theorem weighted (D K H : Nat) (xs : List Nat) (n : Nat) (f : List Nat → Nat) (R : Nat)
    (point : ∀ cs : List Nat, cs.length=n → (∀ c ∈ cs, c ∈ xs) →
      (D*(K+H))^n*f cs ≤ R*prod D cs) :
    (D*(K+H))^n*tally xs n f ≤ R*(D*xs.length+xs.sum)^n := by
  induction n generalizing f R with
  | zero => simpa [tally,prod] using point [] rfl (by simp)
  | succ n ih =>
    let F := fun c => tally xs n (fun cs => f (c::cs))
    have each (c : Nat) (hc : c ∈ xs) :
        (D*(K+H))^(n+1)*F c ≤ R*(D+c)*(D*xs.length+xs.sum)^n := by
      have h := ih (fun cs => D*(K+H)*f (c::cs)) (R*(D+c)) (by
        intro cs len mem
        have h := point (c::cs) (by simp [len]) (by
          intro v hv
          rcases List.mem_cons.mp hv with rfl|t
          · exact hc
          · exact mem v t)
        rw [Nat.pow_succ,prod,Nat.mul_assoc,← Nat.mul_assoc R] at h
        exact h)
      have scale (m C : Nat) (g : List Nat → Nat) :
          tally xs m (fun cs => C*g cs) = C*tally xs m g := by
        induction m generalizing g with
        | zero => rfl
        | succ m im =>
          rw [tally,tally]
          have aux (ys : List Nat) :
              (ys.map (fun a => tally xs m (fun cs => C*g (a::cs)))).sum =
              C*(ys.map (fun a => tally xs m (fun cs => g (a::cs)))).sum := by
            induction ys with
            | nil => simp
            | cons a ys iy =>
              rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons, Nat.mul_add,iy,
                im (fun cs => g (a::cs))]
          exact aux xs
      rw [scale] at h
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact h
    have sum (ys : List Nat) (sub : ∀ c ∈ ys, c ∈ xs) :
        (D*(K+H))^(n+1)*(ys.map F).sum ≤ R*(D*ys.length+ys.sum)*(D*xs.length+xs.sum)^n := by
      induction ys with
      | nil => simp
      | cons c ys iy =>
        have h := Nat.add_le_add (each c (sub c (by simp))) (iy (fun v hv => sub v (by simp [hv])))
        rw [List.map_cons,List.sum_cons,List.length_cons,List.sum_cons,Nat.mul_succ,
          show D*ys.length+D+(c+ys.sum)=D+c+(D*ys.length+ys.sum) by omega,
          Nat.mul_add R, Nat.add_mul, Nat.mul_add]
        exact h
    rw [tally,Nat.pow_succ (D*xs.length+xs.sum),Nat.mul_comm (_^n),← Nat.mul_assoc R]
    exact sum xs (fun _ h => h)

theorem concentration {D K H A : Nat} (pos : 0<K) (xs : List Nat)
    (cap : ∀ c ∈ xs, D+c≤K) (avg : xs.sum≤A*xs.length) (n : Nat) :
    (D*(K+H))^n*tail xs n H ≤ (K*(D+A))^n*xs.length^n := by
  apply Nat.le_trans (weighted D K H xs n _ (K^n) ?_)
  · rw [Nat.mul_pow, Nat.mul_assoc,← Nat.mul_pow (D+A), Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · intro cs len mem
    split
    next h =>
      rw [Nat.mul_one,← len] at *
      exact listBound pos cs (fun c hc => cap c (mem c hc)) h
    next => simp

theorem concrete (xs : List Nat) (cap : ∀ c ∈ xs, c≤3072)
    (avg : xs.sum≤60*xs.length) (n : Nat) :
    (2^19*(2^19+3072+61))^n*tail xs n 61 ≤
      ((2^19+3072)*(2^19+60))^n*xs.length^n :=
  concentration (by decide) xs (fun c h => Nat.add_le_add_left (cap c h) _) avg n

end Mer446
