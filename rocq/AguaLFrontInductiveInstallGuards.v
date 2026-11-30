(** The original block installer rejects counts at least 2^32. Accepted
    execution therefore provides the precise no-wrap facts for allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveInstallCode.
Import ListNotations X64Words AguaL AguaLFrontInductiveInstallCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallGuards.
Local Opaque installIndAllocate W U.
Theorem install_ind_counts p k s signal final:
 step p k installIndBody s=Ok(signal,final)->
 U(locals s 1)<4294967296/\U(locals s 3)<4294967296/\U(locals s 5)<4294967296/\
 step p k installIndAllocate s=Ok(signal,final).
Proof.
 intro Run;cbn[installIndBody installIndCountGuard step evalC evalCmp evalE bind]in Run.
 change(U(W 4294967296))with 4294967296 in Run.
 destruct(4294967296<=?U(locals s 1))eqn:Types;cbn[bind]in Run;[discriminate Run|].
 destruct(4294967296<=?U(locals s 3))eqn:Ctors;cbn[bind]in Run;[discriminate Run|].
 destruct(4294967296<=?U(locals s 5))eqn:Recs;cbn[bind]in Run;[discriminate Run|].
 apply Z.leb_gt in Types,Ctors,Recs;repeat split;assumption.
Qed.
Theorem install_ind_sum a b c:
 U a<4294967296->U b<4294967296->U c<4294967296->
 U(add(add a b)c)=U a+U b+U c/\U a+U b+U c<wordModulus.
Proof.
 intros A B C;pose proof(U_range a);pose proof(U_range b);pose proof(U_range c).
 assert(AB:0<=U a+U b<wordModulus)by(unfold wordModulus;lia).
 assert(ABC:0<=U a+U b+U c<wordModulus)by(unfold wordModulus;lia).
 assert(SumAB:U(add a b)=U a+U b)by(rewrite add_unsigned,Z.mod_small by exact AB;reflexivity).
 split;[rewrite add_unsigned,SumAB,Z.mod_small by exact ABC;reflexivity|lia].
Qed.
End AguaLFrontInductiveInstallGuards.
Print Assumptions AguaLFrontInductiveInstallGuards.install_ind_counts.
