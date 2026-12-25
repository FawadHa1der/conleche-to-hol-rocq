(** Controls on actual LeanPort admission and execution, including
    the first-hit gap and preservation of unevaluated arguments. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable NeutralRead NeutralCost NeutralAdmit NeutralBatch AutoPriorTests.
From Joint Require SliceFast NeutralRaw NeutralBridge.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Example gap :
  SliceFast.run 2 [stub] [fresh]=None /\
  NeutralRaw.run 2 [q] a [stub] [fresh]=Some [next;stub] /\
  NeutralRaw.run 1 [q] a [stub] [fresh]=None /\
  NeutralRaw.run 2 [q] a [cycle;stub] [fresh]=None /\
  NeutralRaw.run 2 [q] a [stub;cycle] [fresh]=Some [next;stub;cycle].
Proof. vm_compute. repeat split. Qed.

Definition b:=arr (arr a a) (arr a (arr a a)).
Definition ns:=[p;q;r;z].
Definition xs:rows:=[Some [2;1;0];Some [1;0;1];Some [];None].
Definition reqs:=requests ns b [] xs.
Definition out:=install ns b [] [] xs.
Definition predicted:=[0;1;1;0;2].
Definition src:=calls ns [3;2] (EBVar 0).
Definition dst:=calls ns predicted (EBVar 0).

Example nested_neutral :
  check_declarations 32 [] reqs=Accept out /\
  NeutralRaw.run 32 [] b [] reqs=Some out /\
  accept ns b out=Some xs /\ plan (costs xs) [3;2]=(3,predicted) /\
  check 32 out [] (ctx [b]) src (paint b)=Accept tt /\
  whnf 2 out [] (ctx [b]) src=Decline OutOfFuel /\
  whnf 3 out [] (ctx [b]) src=Accept dst /\
  check 32 out [] (ctx [b]) dst (paint b)=Accept tt /\
  check_defeq 32 out [] (ctx [b]) src dst=Accept tt.
Proof. vm_compute. repeat split. Qed.

Example forward_reference :
  check_declarations 32 [] (rev reqs)=Reject UnknownConstant /\
  NeutralRaw.run 32 [] b [] (rev reqs)=None /\
  NeutralRaw.run 32 [] b out reqs=None.
Proof. vm_compute. repeat split. Qed.

Definition delta:=ELam NameAnon BDefault (paint b) (EApp (EBVar 0) (EBVar 0)).
Definition omega:=EApp delta delta.
(** This is a raw control. No claim of typing for omega. *)
Example untouched :
  whnf 12 out [] empty_context omega=Decline OutOfFuel /\
  whnf 2 out [] empty_context (calls ns [0;3;2] omega)=Accept (calls ns [0;3;2] omega) /\
  whnf 3 out [] empty_context (calls ns [3;2] omega)=Accept (calls ns predicted omega).
Proof. vm_compute. repeat split. Qed.

Definition two:rows:=[Some [1;0];None;None].
Example choice :
  plan (costs two) [2;0]=(1,[1;0;0]) /\
  check_declarations 2 [] (requests [p;q;r] a [] two)=Accept (install [p;q;r] a [] [] two) /\
  whnf 3 (install [p;q;r] a [] [] two) [] (ctx [a]) (calls [p;q;r] [2;0] (EBVar 0))=
    Accept (calls [p;q;r] [1;0;0] (EBVar 0)).
Proof. vm_compute. repeat split. Qed.

Print Assumptions gap.
Print Assumptions nested_neutral.
Print Assumptions forward_reference.
Print Assumptions untouched.
Print Assumptions choice.
