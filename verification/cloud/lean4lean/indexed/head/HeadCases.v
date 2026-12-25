(** Direct controls over raw LeanPort environments, with no claim of
    admissibility for these deliberately partial or cyclic tables. *)
From Stdlib Require Import List NArith Arith Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep HeadExact HeadPath HeadDecide HeadResult HeadDecision.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition a:=NameNum NameAnon 13.
Definition b:=NameNum NameAnon 27.
Definition c:=NameNum NameAnon 90.
Definition x:=EBVar 0.
Definition ty:=ESort LZero.
Definition ax n:=row n ty HintOpaque None.
Definition def n w:=row n ty HintAbbrev (Some (ELam b BImplicit x (wrap w x))).
Definition run f env w:=whnf f env [] empty_context (wrap w x).
Definition grow:=[def a [b;c];def b [a;c;c]].
Definition hide:=[def a [b;a;c];ax b].
Definition repeat_calls:=[def a [b;b];def b []].

Example cycles :
  decide grow [a]=None /\ decide hide [a]=Some ([a],[b;a;c]) /\
  decide repeat_calls [a;a]=Some ([a;b;b;a;b;b],[]).
Proof. vm_compute. repeat split. Qed.

Example expanding : forall fuel,run fuel grow [a]=Decline OutOfFuel.
Proof.
  intro fuel. pose proof (@outcome grow [a] fuel [] empty_context x
    (fun _=>eq_refl) eq_refl) as h. now rewrite (proj1 cycles) in h.
Qed.

Example shadow :
  decide (ax a::grow) [a;c]=Some ([],[a;c]) /\
  decide (grow++[ax a]) [a;c]=None.
Proof. vm_compute. repeat split. Qed.

Example untouched :
  run 2 hide [a]=Decline OutOfFuel /\
  run 3 hide [a]=Accept (wrap [b;a;c] x) /\
  run 3 (hide++[def c [c]]) [a]=Accept (wrap [b;a;c] x) /\
  run 2 hide [c]=Reject UnknownConstant.
Proof. vm_compute. repeat split. Qed.

Example absent_after_two :
  let e:=[def a [b];def b [c]] in
  decide e [a]=Some ([a;b],[c]) /\
  run 2 e [a]=Decline OutOfFuel /\ run 3 e [a]=Reject UnknownConstant.
Proof. vm_compute. repeat split. Qed.

Example outside :
  let e:=[row a ty HintOpaque (Some (ELam b BDefault ty (EBVar 1)))] in
  read e a=None /\ decide e [a;c]=Some ([],[a;c]) /\
  scan e 1 [a;c]=None /\ run 3 e [a;c]=Reject LooseBoundVariable.
Proof. vm_compute. repeat split. Qed.

Example native_guard :
  let n:=core_reduce_nat_name in
  decide [ax n] [n]=Some ([],[n]) /\
  run 2 [ax n] [n]=Accept (wrap [n] x) /\
  whnf 2 [ax n] [] empty_context (wrap [n] (EConst b []))=Decline UnsupportedExpression.
Proof. vm_compute. repeat split. Qed.

Example support_guard :
  whnf 2 hide [] empty_context (wrap [b] (ELit (LitNat 0)))=Decline UnsupportedExpression /\
  whnf 0 hide [] empty_context (wrap [b] (ELit (LitNat 0)))=Decline OutOfFuel.
Proof. vm_compute. repeat split. Qed.

Print Assumptions cycles.
Print Assumptions expanding.
Print Assumptions shadow.
Print Assumptions untouched.
Print Assumptions absent_after_two.
Print Assumptions outside.
Print Assumptions native_guard.
Print Assumptions support_guard.
