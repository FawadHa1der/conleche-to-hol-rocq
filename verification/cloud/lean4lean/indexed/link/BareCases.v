(** Native callbacks can intervene even on a publicly installed table
    and a closed argument that passes the public type check. *)
From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadPath HeadStep HeadExact HeadDecide.
From Bridge Require Import Bare.
Import ListNotations.

Definition a:=NameNum NameAnon 17.
Definition b:=NameNum NameAnon 27.
Definition c:=NameNum NameAnon 34.
Definition n:=core_reduce_bool_name.
Definition m:=core_reduce_nat_name.
Definition ty:=ESort LZero.
Definition arr:=EPi NameAnon BDefault ty ty.
Definition x:=EConst a [].
Definition value u:=ELam NameAnon BDefault ty (wrap u (EBVar 0)).
Definition ax i t:=InputAxiom i [] t false.
Definition def i u:=InputDefinition HintOpaque i [] arr (value u) InputSafe.
Definition put i u:=row i arr HintOpaque (Some (value u)).
Definition batch:=[ax a ty; ax n arr;def m [n];def b [n];def c [m]].
Definition env:=[put c [m];put b [n];put m [n];row n arr HintOpaque None;row a ty HintOpaque None].
Definition seen f u:=whnf f env [] empty_context (wrap u x).
Definition typed u:=check 6 env [] empty_context (wrap u x) ty.

Example checked :
  check_declarations 6 [] batch=Accept env /\
  typed [n]=Accept tt /\ typed [b]=Accept tt /\
  typed [c]=Accept tt /\ typed [c;b]=Accept tt.
Proof. vm_compute. repeat split. Qed.

(** At [b] the callback is the assumption reached after one step.
    At [c] it is a forwarding definition before the assumption. *)
Example first_trip :
  decide env [b]=Some ([b],[n]) /\ decide env [c]=Some ([c;m],[n]) /\
  trip env x [b] [b] (Held n [])=Some 1 /\
  trip env x [c] [c;m] (Held n [])=Some 1 /\
  seen 2 [n]=Decline UnsupportedExpression /\
  seen 2 [b]=Decline OutOfFuel /\ seen 3 [b]=Decline UnsupportedExpression /\
  seen 2 [c]=Decline OutOfFuel /\ seen 3 [c]=Decline UnsupportedExpression.
Proof. vm_compute. repeat split. Qed.

(** An identical visited prefix can behave differently if another
    call shields the bare constant. The suffix remains untouched. *)
Example hidden :
  decide env [c;b]=Some ([c;m],[n;b]) /\
  trip env x [c;b] [c;m] (Held n [b])=None /\
  seen 2 [c;b]=Decline OutOfFuel /\ seen 3 [c;b]=Accept (wrap [n;b] x) /\
  seen 2 [n;c]=Accept (wrap [n;c] x).
Proof. vm_compute. repeat split. Qed.

Example thresholds :
  run_whnf_rounds 1 (step NormalReduction env [] empty_context 2) (wrap [c] x)=Decline OutOfFuel /\
  run_whnf_rounds 2 (step NormalReduction env [] empty_context 2) (wrap [c] x)=Decline UnsupportedExpression /\
  run_whnf_rounds 2 (step EagerReduction env [] empty_context 2) (wrap [c;b] x)=Decline OutOfFuel /\
  run_whnf_rounds 3 (step EagerReduction env [] empty_context 2) (wrap [c;b] x)=Accept (wrap [n;b] x).
Proof. vm_compute. repeat split. Qed.

(** These two raw tables are outside the admission claim. At a missing
    callback name the lookup fails first. A syntactically infinite loop
    can be interrupted by a callback on its first visit. *)
Example interrupted :
  let bad:=[put m [m]] in
  whnf 2 [] [] empty_context (wrap [m] x)=Reject UnknownConstant /\
  decide bad [m]=None /\
  scan bad 1 [m]=Some ([m],Spent) /\
  trip bad x [m] [m] Spent=Some 0 /\
  whnf 2 bad [] empty_context (wrap [m] x)=Decline UnsupportedExpression.
Proof. vm_compute. repeat split. Qed.

Print Assumptions checked.
Print Assumptions first_trip.
Print Assumptions hidden.
Print Assumptions thresholds.
Print Assumptions interrupted.
