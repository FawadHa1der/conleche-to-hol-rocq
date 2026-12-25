(** Independent public checks on three tagged identity declarations.
    The last call is a neutral application to a closed payload. *)
From Stdlib Require Import List Arith NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep.
Import ListNotations.

Definition id h := NameNum NameAnon (N.of_nat h).
Definition payload := ESort LZero.
Definition dom := ESort (LSucc LZero).
Definition ty := EPi NameAnon BDefault dom dom.
Definition body h := ELam NameAnon BDefault dom (Nat.iter h EMData (EBVar 0)).
Definition request h := InputDefinition HintOpaque (id h) [] ty (body h) InputSafe.
Definition entry h := row (id h) ty HintOpaque (Some (body h)).
Definition batch := [request 1; request 2; request 3; InputAxiom (id 0) [] ty false].
Definition env := [row (id 0) ty HintOpaque None; entry 3; entry 2; entry 1].
Definition answer := call (id 0) payload.
Definition up := wrap [id 1; id 2; id 3] answer.
Definition down := wrap [id 3; id 2; id 1] answer.
Definition cold := call (id 3) answer.

Example admitted :
  check_declarations 8 [] batch=Accept env /\
  check 8 env [] empty_context up dom=Accept tt /\
  check 8 env [] empty_context down dom=Accept tt /\
  check 8 env [] empty_context cold dom=Accept tt /\
  check 8 env [] empty_context answer dom=Accept tt.
Proof. vm_compute. repeat split. Qed.

Definition boundary x :=
  map (fun f=>whnf f env [] empty_context x) (seq 0 6)=repeat (Decline OutOfFuel) 6 /\
  whnf 6 env [] empty_context x=Accept answer.

Example depth : boundary cold /\ boundary up /\ boundary down.
Proof. vm_compute. repeat split. Qed.

Definition rounds m x :=
  run_whnf_rounds m (step NormalReduction env [] empty_context 5) x.
Definition limit m x := rounds m x=Decline OutOfFuel /\ rounds (S m) x=Accept answer.

Example budget : limit 1 cold /\ limit 3 up /\ limit 3 down.
Proof. vm_compute. repeat split. Qed.

Print Assumptions admitted.
Print Assumptions depth.
Print Assumptions budget.
