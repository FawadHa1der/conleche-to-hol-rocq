(** Counterexamples to erasing the public support test, treating a
    suspended value as a terminal word, skipping native preemption,
    or resolving every lambda-headed declaration as a value. *)
From Stdlib Require Import List Arith NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower
  ComposeData PickTable NeutralRead NeutralAdmit MixedCases.
From Joint Require Reduction.
From Front Require Import HeadScan HeadStep HeadDecide.
From Bridge Require CostTable Alarm Fast Bare Observe.
From Live Require Eta Probe Compressed Suspend.
Import ListNotations.

Example cut :
  Probe.run Eta.env [r;z]=Some (Probe.Known (Observe.Hold r [z])) /\
  Probe.run Eta.env [Eta.c;r;z]=Some (Probe.Pause true Eta.y [r;z]) /\
  Probe.run Eta.env [z]=Some (Probe.Pause true Eta.y []) /\
  Probe.run Eta.env [Eta.c]=Some (Probe.Pause true Eta.y []) /\
  Compressed.evaluate 3 Eta.env [] g [Eta.c;r;z] x=Accept (Eta.output (wrap [r;z] x)) /\
  Compressed.evaluate 3 Eta.env [] g [Eta.c] (Eta.probe Reduction.omega)=
    Accept (Eta.output (Eta.probe Reduction.omega)).
Proof. vm_compute. repeat split. Qed.

Example last_round :
  let run m:=Compressed.skip NormalReduction Eta.env [] g false m 2 [Eta.c] x in
  run 2=Decline OutOfFuel /\ run 3=Accept Eta.y /\
  Probe.inspect Eta.env [z] true false=Some (Probe.Pause false Eta.y []) /\
  Probe.inspect Eta.env [z] false false=Some (Probe.Known Observe.Fail).
Proof. vm_compute. repeat split. Qed.

Example unsupported :
  let bad:=ELit (LitNat 0) in
  whnf_method (checker_mode EagerReduction 3 Eta.env []) g (call Eta.c bad)=Accept (Eta.output bad) /\
  whnf 0 Eta.env [] g (call Eta.c bad)=Decline OutOfFuel /\
  whnf 3 Eta.env [] g (call Eta.c bad)=Decline UnsupportedExpression /\
  Compressed.evaluate 3 Eta.env [] g [Eta.c] bad=Decline UnsupportedExpression.
Proof. vm_compute. repeat split. Qed.

Definition n:=core_reduce_bool_name.
Definition m:=core_reduce_nat_name.
Definition a:=index 103.
Definition t:=EConst a [].
Definition ty:=paint (D b).
Definition fw:=ELam NameAnon BDefault (paint b) (call n (EBVar 0)).
Definition requests:=Eta.batch++[InputAxiom a [] (paint b) false;submit exposed n [] ty eta;
  submit exposed m [] ty fw].
Definition native:=entry exposed m [] ty fw::entry exposed n [] ty eta::
  row a (paint b) HintOpaque None::Eta.env.

Example interrupts :
  check_declarations 7 [] requests=Accept native /\
  check 7 native [] empty_context (call n t) (paint b)=Accept tt /\
  check 7 native [] empty_context (call m t) (paint b)=Accept tt /\
  check 7 native [] empty_context (call m (call z t)) (paint b)=Accept tt /\
  Probe.run native [m]=Some (Probe.Pause true Eta.y []) /\
  whnf 2 native [] empty_context (call n t)=Decline UnsupportedExpression /\
  Compressed.evaluate 2 native [] empty_context [m] t=Decline UnsupportedExpression /\
  Compressed.evaluate 3 native [] empty_context [m;z] t=Accept (Eta.output (call z t)).
Proof. vm_compute. repeat split. Qed.

Definition d:=index 104.
Definition meta:=ELam NameAnon BDefault (paint b) (EMData (EBVar 0)).
Definition more:=Eta.batch++[submit exposed d [] ty meta].
Definition outside:=entry exposed d [] ty meta::Eta.env.

Example undecided :
  check_declarations 7 [] more=Accept outside /\
  check 7 outside [] g (call d x) (paint b)=Accept tt /\
  Probe.run outside [d]=None /\
  whnf 2 outside [] g (call d x)=Decline OutOfFuel /\
  whnf 3 outside [] g (call d x)=Accept x /\
  Compressed.evaluate 3 outside [] g [d] x=Accept x.
Proof. vm_compute. repeat split. Qed.

Example exponential :
  let huge:=CostTable.Test.graph 64 in
  let query:=[CostTable.Test.key 64;d] in
  CostTable.plan (CostTable.table huge) query=(36893488147419103231%N,[d]) /\
  Compressed.evaluate 3 huge [] g query x=Decline OutOfFuel.
Proof. vm_compute. repeat split. Qed.

Print Assumptions cut.
Print Assumptions last_round.
Print Assumptions unsupported.
Print Assumptions interrupts.
Print Assumptions undecided.
Print Assumptions exponential.
