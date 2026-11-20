(** Exact effects of the actual front_run iteration after its real line
    call: EOF returns zero; a strictly advancing nonzero cursor continues. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontRunCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontRunCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRunIteration.
Definition frontRunCounted middle next:=setLoc(setLocs middle[1%nat;2%nat][W 1;next])3(add(locals middle 3)(W 1)).
Definition frontRunAdvanced middle next:=setLoc(frontRunCounted middle next)0 next.
Theorem front_run_iteration_call p k name s signal final:
 step p k(frontRunIteration name)s=Ok(signal,final)->
 exists values middle,invoke p k name[locals s 0]s=Ok(values,middle).
Proof.
 unfold frontRunIteration;cbn[step evalArgs evalE bind];
 destruct(invoke p k name[locals s 0]s)as[[values middle]|error]eqn:Call;cbn[bind];[|discriminate].
 intro Run;exists values,middle;reflexivity.
Qed.
Local Opaque U W add.
Theorem front_run_iteration_eof p k name s middle:
 invoke p k name[locals s 0]s=Ok([W 1;W 0],middle)->
 step p k(frontRunIteration name)s=Ok(Returned[W 0],frontRunCounted middle(W 0)).
Proof.
 intro Call;unfold frontRunIteration;cbn[step evalArgs evalE bind];rewrite Call.
 cbn[bind step evalC evalE evalCmp evalBin setLocs setLoc locals Nat.eqb hd tl].
 assert(One:eqb(W 1)(W 0)=false)by reflexivity.
 rewrite One;cbn[step evalArgs evalE evalC evalCmp bind locals setLoc setLocs Nat.eqb hd tl].
 rewrite eqb_refl;cbn[step evalArgs evalE bind];reflexivity.
Qed.
Theorem front_run_iteration_next p k name s middle next:
 invoke p k name[locals s 0]s=Ok([W 1;next],middle)->
 next<>W 0->U(locals middle 0)<U next->
 step p k(frontRunIteration name)s=Ok(Normal,frontRunAdvanced middle next).
Proof.
 intros Call Nonzero Progress;unfold frontRunIteration;cbn[step evalArgs evalE bind];rewrite Call.
 cbn[bind step evalC evalE evalCmp evalBin setLocs setLoc locals Nat.eqb hd tl].
 assert(One:eqb(W 1)(W 0)=false)by reflexivity.
 rewrite One;cbn[step evalArgs evalE evalC evalCmp bind locals setLoc setLocs Nat.eqb hd tl].
 rewrite(proj2(eqb_false _ _)Nonzero);cbn[step evalArgs evalE evalC evalCmp bind locals setLoc setLocs Nat.eqb hd tl].
 assert(Forward:(U next<=?U(locals middle 0))=false)by(apply Z.leb_gt;exact Progress).
 rewrite Forward;cbn[step evalE bind];reflexivity.
Qed.
Theorem front_run_iteration_locals middle next:locals(frontRunAdvanced middle next)0=next /\
 heap(frontRunAdvanced middle next)=heap middle.
Proof. split;reflexivity. Qed.
Theorem front_run_loop_unfold p fuel name s:
 exec p(Datatypes.S fuel)(frontRunLoop name)s=
 if U(locals s 0)<?U(W(Z.of_nat(List.length(bytes(heap s)243))))then
 bind(step p(exec p fuel)(frontRunIteration name)s)
 (fun result=>let '(signal,middle):=result in match signal with
 |Normal=>exec p fuel(frontRunLoop name)middle
 |Broke=>Ok(Normal,middle)|Returned values=>Ok(Returned values,middle)end)
 else Ok(Normal,s).
Proof. reflexivity. Qed.
End AguaLFrontRunIteration.
