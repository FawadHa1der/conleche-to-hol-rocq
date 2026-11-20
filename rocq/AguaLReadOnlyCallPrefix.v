(** Real read-only helper calls and assignment prefixes preserve memory and
    protected input locals; no helper execution is supplied as a premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLBceState AguaLHeapReadOnly AguaLMkPackedCode.
Import ListNotations AguaL AguaLBceState AguaLHeapReadOnly AguaLMkPackedCode.
Unset Implicit Arguments.
Module AguaLReadOnlyCallPrefix.
Definition prefixDestSafe protected x:=forallb(fun y=>negb(Nat.eqb y x))protected.
Fixpoint readPrefixSafeb protected readName c:=match c with
 |Skip|Stop _=>true
 |Assign x _=>prefixDestSafe protected x
 |Seq a b|Ite _ a b=>readPrefixSafeb protected readName a&&readPrefixSafeb protected readName b
 |Call xs name _=>String.eqb name readName&&forallb(prefixDestSafe protected)xs
 |_=>false end.
Lemma prefix_destinations protected xs:
 forallb(prefixDestSafe protected)xs=true->forall y,In y protected->~In y xs.
Proof.
 rewrite forallb_forall;intros Safe y Member Dest;specialize(Safe y Dest).
 unfold prefixDestSafe in Safe;rewrite forallb_forall in Safe;specialize(Safe y Member).
 rewrite Nat.eqb_refl in Safe;discriminate.
Qed.
Theorem read_prefix_frame protected readName fd p fuel c s r final:
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->readPrefixSafeb protected readName c=true->
 step p(exec p fuel)c s=Ok(r,final)->
 r=Normal /\heap final=heap s /\forall y,In y protected->locals final y=locals s y.
Proof.
 intros Lookup ReadOnly;revert s r final;induction c;intros initial r final Safe Run;cbn[readPrefixSafeb]in Safe;try discriminate;cbn[step]in Run.
 - injection Run as Signal State;subst r final;repeat split;reflexivity.
 - read_eval Run;injection Run as Signal State;subst r final;split;[reflexivity|];split;[reflexivity|].
   intros y Member;apply setLoc_out;intro Eq;subst n;unfold prefixDestSafe in Safe;rewrite forallb_forall in Safe.
   specialize(Safe y Member);rewrite Nat.eqb_refl in Safe;discriminate.
 - apply andb_true_iff in Safe as[A B].
   destruct(step p(exec p fuel)c1 initial)as[[signal mid]|error]eqn:First;cbn[bind]in Run;[|discriminate].
   destruct(IHc1 initial signal mid A First)as[Signal[Heap Keep]];subst signal.
   destruct(IHc2 mid r final B Run)as[Last[HeapFinal KeepFinal]];split;[exact Last|];split;[now rewrite HeapFinal|].
   intros y Member;rewrite KeepFinal,Keep by exact Member;reflexivity.
 - apply andb_true_iff in Safe as[A B];read_eval Run;destruct b;[eapply IHc1|eapply IHc2];eassumption.
 - apply andb_true_iff in Safe as[Name Dest];apply String.eqb_eq in Name;rewrite Name in Run;read_eval Run.
   match type of Run with
   |context[invoke _ _ ?fn ?args ?start]=>
    destruct(invoke p(exec p fuel)fn args start)as[[values mid]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
    pose proof(heap_read_only_invoke p fuel readName fd args start values mid Lookup ReadOnly Call)as State;subst mid;
    injection Run as Signal Output;subst r final;split;[reflexivity|];split;
    [apply setLocs_heap|intros y Member;apply setLocs_out;eapply prefix_destinations;eassumption]
   end.
 - read_eval Run;discriminate.
Qed.
Definition prefixChain (commands:list stmt) tail:=fold_right Seq tail commands.
Theorem read_prefix_chain protected readName fd p fuel commands tail s r final:
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->forallb(readPrefixSafeb protected readName)commands=true->
 step p(exec p fuel)(prefixChain commands tail)s=Ok(r,final)->
 exists prepared,heap prepared=heap s /\(forall y,In y protected->locals prepared y=locals s y) /\
 step p(exec p fuel)tail prepared=Ok(r,final).
Proof.
 intros Lookup ReadOnly;revert s;induction commands as[|c commands IH];intros s Safe Run.
 - exists s;repeat split;auto.
 - cbn[forallb]in Safe;apply andb_true_iff in Safe as[Head Rest].
   cbn[prefixChain fold_right]in Run;rewrite step_sequence in Run.
   destruct(step p(exec p fuel)c s)as[[signal mid]|error]eqn:First;cbn[bind]in Run;[|discriminate].
   destruct(read_prefix_frame protected readName fd p fuel c s signal mid Lookup ReadOnly Head First)as[Signal[Heap Keep]];subst signal.
   destruct(IH mid Rest Run)as[prepared[HeapFinal[KeepFinal Tail]]].
   exists prepared;split;[now rewrite HeapFinal|];split;[|exact Tail].
   intros y Member;rewrite KeepFinal,Keep by exact Member;reflexivity.
Qed.
End AguaLReadOnlyCallPrefix.
Print Assumptions AguaLReadOnlyCallPrefix.read_prefix_chain.
