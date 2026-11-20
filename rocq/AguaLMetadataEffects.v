(** A checked metadata-only body preserves its result local and physical
    frame; allowed helper calls are proved read-only from their actual body. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLHeapReadOnly AguaLMetadataFrame.
Import ListNotations X64Words AguaL AguaLBceState AguaLHeapReadOnly AguaLMetadataFrame.
Unset Implicit Arguments.
Module AguaLMetadataEffects.
Fixpoint metadataSafeb column keep readName c:=match c with
 |Skip|Stop _=>true
 |Assign x _=>negb(Nat.eqb x keep)
 |St32T a _ _ _=>Nat.eqb a column
 |Seq a b|Ite _ a b=>metadataSafeb column keep readName a&&metadataSafeb column keep readName b
 |Call xs name _=>String.eqb name readName&&forallb(fun x=>negb(Nat.eqb x keep))xs
 |_=>false end.
Lemma metadata_destinations xs keep:forallb(fun x=>negb(Nat.eqb x keep))xs=true->~In keep xs.
Proof.
 rewrite forallb_forall;intros Safe In;specialize(Safe keep In);rewrite Nat.eqb_refl in Safe;discriminate.
Qed.
Theorem metadata_step_frame column keep readName fd p fuel c s r final:
 lookup p readName=Some fd->heapReadOnlyb(body fd)=true->metadataSafeb column keep readName c=true->
 step p(exec p fuel)c s=Ok(r,final)->r=Normal /\locals final keep=locals s keep /\MetadataFrame column(heap s)(heap final).
Proof.
 intros Lookup ReadOnly;revert s r final;induction c;intros initial r final Safe Run;cbn[metadataSafeb]in Safe;try discriminate;cbn[step]in Run.
 - injection Run as Signal State;subst r final;split;[reflexivity|];split;[reflexivity|apply metadata_refl].
 - read_eval Run;injection Run as Signal State;subst r final;split;[reflexivity|];split;[|apply metadata_refl].
   apply setLoc_out;intro Eq;subst n;rewrite Nat.eqb_refl in Safe;discriminate.
 - apply andb_true_iff in Safe as[A B].
   destruct(step p(exec p fuel)c1 initial)as[[signal mid]|error]eqn:First;cbn[bind]in Run;[|discriminate].
   destruct(IHc1 initial signal mid A First)as[Signal[Keep Frame]];subst signal.
   destruct(IHc2 mid r final B Run)as[Last[KeepFinal FrameFinal]];split;[exact Last|];split;[now rewrite KeepFinal|].
   eapply metadata_trans;[exact Frame|exact FrameFinal].
 - apply andb_true_iff in Safe as[A B];read_eval Run;destruct b;[eapply IHc1|eapply IHc2];eassumption.
 - apply andb_true_iff in Safe as[Name Dest];apply String.eqb_eq in Name;rewrite Name in Run.
   read_eval Run.
   match type of Run with
   |context[invoke _ _ ?fn ?args ?start]=>
     destruct(invoke p(exec p fuel)fn args start)as[[values mid]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
     pose proof(heap_read_only_invoke p fuel readName fd args start values mid Lookup ReadOnly Call)as State;subst mid;
     injection Run as Signal Output;subst r final;split;[reflexivity|];split;
     [apply setLocs_out;apply metadata_destinations;exact Dest|rewrite setLocs_heap;apply metadata_refl]
   end.
 - read_eval Run;discriminate.
 - apply Nat.eqb_eq in Safe;subst n;read_eval Run.
   destruct(U w0 / 2 <? Z.of_nat(List.length(words(heap initial)(tierA column w))))eqn:Inside;[|discriminate].
   injection Run as Signal State;subst r final;split;[reflexivity|];split;[reflexivity|apply metadata_half].
Qed.
End AguaLMetadataEffects.
Print Assumptions AguaLMetadataEffects.metadata_step_frame.
