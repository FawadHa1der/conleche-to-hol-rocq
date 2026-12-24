(** One finite candidate found by fanout.mjs. Import the executable
    checker only. No optimality claim for this enlarged grammar. *)
From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
Import ListNotations.
Definition B := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition C := EPi NameAnon BDefault B B.
Definition T := EPi NameAnon BDefault C C.
Definition I := ELam NameAnon BDefault B (EBVar 0).
Definition key j := NameNum NameAnon (N.of_nat j).
Fixpoint calls j n x :=
  match n with 0=>x | S k=>EApp (EConst (key j) []) (calls j k x) end.
Definition request j d :=
  InputDefinition HintOpaque (key j) [] T
    (ELam NameAnon BDefault C (calls (Nat.pred j) d (EBVar 0))) InputSafe.
Definition inputs :=
  map (fun p=>request (fst p) (snd p)) (combine (seq 0 9) [0;2;3;3;4;4;4;4;4]).
Definition history := check_declarations 2 [] inputs.
Definition table := match history with Accept ds=>ds | _=>[] end.
Definition program := calls 8 4 I.
Example admitted_nine : length table=9.
Proof. vm_compute. reflexivity. Qed.
Example checked_four : check 2 table [] empty_context program C=Accept tt.
Proof. vm_compute. reflexivity. Qed.
Example normal : whnf 3 table [] empty_context program=Decline OutOfFuel.
Proof. vm_compute. reflexivity. Qed.
Example eager :
  whnf_method (checker_mode EagerReduction 3 table []) empty_context program=Accept I.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions admitted_nine.
Print Assumptions checked_four.
Print Assumptions normal.
Print Assumptions eager.
