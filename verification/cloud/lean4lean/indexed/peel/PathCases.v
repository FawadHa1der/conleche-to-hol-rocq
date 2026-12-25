(** A short admitted table with a bare argument and a callback
    after 2^65 forwarding steps, plus small runnable controls. *)
From Stdlib Require Import List Arith NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep HeadDecide.
From Bridge Require CostTable Bare.
From Live Require Metadata.
From Peel Require Charge Strip Lookup Path Signals.
Import ListNotations CostTable.Test.

Definition a:=key 71.
Definition warm:=key 72.
Definition cold:=key 73.
Definition hook:=core_reduce_bool_name.
Definition stop:=key 74.
Definition x:=EConst a [].
Definition tagged h w:=ELam NameAnon BDefault B (Metadata.layers h (wrap w (EBVar 0))).
Definition request n h w:=InputDefinition HintOpaque n [] T (tagged h w) InputSafe.
Definition put n h w:=HeadStep.row n T HintOpaque (Some (tagged h w)).
Definition requests:=batch 64++[InputAxiom a [] B false;InputAxiom stop [] T false;
    request warm 4 [key 64];request cold 1 [];request hook 9 []].
Definition graph':=put hook 9 []::put cold 1 []::put warm 4 [key 64]::
    HeadStep.row stop T HintOpaque None::HeadStep.row a B HintOpaque None::graph 64.
Definition query':=[warm;hook].
Definition early:=[cold;hook].

Example public :
  check_declarations 14 [] requests=Accept graph' /\
  check 14 graph' [] empty_context (wrap query' x) B=Accept tt /\
  check 14 graph' [] empty_context (wrap early x) B=Accept tt.
Proof. vm_compute. repeat split. Qed.

Example large :
  Path.plan (Path.table graph') query'=(36893488147419103233%N,[],11,6,9) /\
  Signals.alarm graph' x query'=Some (36893488147419103232%N,6) /\
  Signals.alarm graph' x (query'++[cold])=None.
Proof. vm_compute. repeat split. Qed.

Theorem witness :
  exists ds i,
    decide (Strip.erase graph') query'=Some (ds,[]) /\
    N.of_nat (length ds)=36893488147419103233%N /\
    Bare.trip (Strip.erase graph') x query' ds Spent=Some i /\
    N.of_nat i=36893488147419103232%N /\
    Charge.high graph' (firstn i ds)=6.
Proof.
  pose proof (@Lookup.admitted 14 requests graph' (proj1 public)) as ord.
  destruct (@Path.realize graph' query' ord) as (ds & r & hit & cost).
  rewrite (proj1 large) in cost. injection cost as len eq _ _ _. subst r.
  pose proof (@Signals.exact graph' x query' ds [] ord hit) as alarm.
  rewrite (proj1 (proj2 large)) in alarm.
  destruct (Bare.trip _ _ _ _ _) as [i|] eqn:trip;[|discriminate].
  injection alarm as index price. exists ds,i. split;[exact hit|]. split;[symmetry;exact len|].
  split;[exact trip|]. split;[symmetry;exact index|symmetry;exact price].
Qed.

Example preempt :
  Path.plan (Path.table graph') early=(2%N,[],11,3,9) /\
  Signals.alarm graph' x early=Some (1%N,3) /\
  whnf 3 graph' [] empty_context (wrap early x)=Decline OutOfFuel /\
  whnf 4 graph' [] empty_context (wrap early x)=Decline UnsupportedExpression /\
  Signals.alarm graph' x [hook]=Some (0%N,0) /\
  whnf 2 graph' [] empty_context (wrap [hook] x)=Decline UnsupportedExpression.
Proof. vm_compute. repeat split. Qed.

Example stopped :
  Path.plan (Path.table graph') [cold;stop;warm;hook]=(1%N,[stop;warm;hook],3,0,1) /\
  Signals.alarm graph' x [cold;stop;warm;hook]=None /\
  whnf 4 graph' [] empty_context (wrap [cold;stop;warm;hook] x)=
    Accept (wrap [stop;warm;hook] x).
Proof. vm_compute. repeat split. Qed.

(** Duplicate rows here are deliberately outside public admission. *)
Example hidden :
  let raw:=put cold 7 []::graph' in
  Path.plan (Path.table raw) early=(2%N,[],11,9,9) /\
  Signals.alarm raw x early=Some (1%N,9) /\
  check_declarations 14 graph' [request cold 7 []]=Reject DuplicateDeclaration.
Proof. vm_compute. repeat split. Qed.

Print Assumptions public.
Print Assumptions large.
Print Assumptions witness.
Print Assumptions preempt.
Print Assumptions stopped.
Print Assumptions hidden.
