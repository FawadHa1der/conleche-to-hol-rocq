(** The ordered source effect of discovering dependency positions: mark
    each previously unmarked later position and append it to the work stack. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistWalk SourceHoistMarkLookup SourceHoistStackBounds.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistNoteFold.
Definition eligible index current(target:SourceHoistWalk.Target)(found:option nat):bool:=match found with
 |None=>false|Some position=>Nat.ltb index position&&negb(Nat.eqb position current)&&
 match nth position target None with None=>true|Some _=>false end end.
Definition step index current found(target:SourceHoistWalk.Target)(stack:list nat):=
 match found with
 |None=>(target,stack)
 |Some chosen=>if eligible index current target found then(SourceHoistWalk.mark chosen index target,stack++[chosen])else(target,stack)
 end.
Fixpoint notes lookup index current(names:list Name)target stack:=match names with
 |[]=>(target,stack)
 |name::rest=>let next:=step index current(SourceHoistIndex.get lookup name)target stack in
   notes lookup index current rest(fst next)(snd next)
 end.
Theorem append lookup index current left right target stack:
 notes lookup index current(left++right)target stack=
 let middle:=notes lookup index current left target stack in notes lookup index current right(fst middle)(snd middle).
Proof.
 revert target stack;induction left;intros target stack;cbn[notes app];[reflexivity|apply IHleft].
Qed.
Theorem marked_skip index current target stack chosen prior:
 nth_error target chosen=Some(Some prior)->step index current(Some chosen)target stack=(target,stack).
Proof.
 intro Found;unfold step,eligible;rewrite(nth_error_nth target chosen None Found),andb_false_r;reflexivity.
Qed.
Theorem idempotent index current found target stack:
 (forall chosen,found=Some chosen->chosen<List.length target)->
 let after:=step index current found target stack in step index current found(fst after)(snd after)=after.
Proof.
 intro Bounded;destruct found as[chosen|];[|reflexivity].
 unfold step at 1;destruct(eligible index current target(Some chosen))eqn:Eligible;cbn[fst snd].
 - apply marked_skip with(prior:=index);apply SourceHoistMarkLookup.mark_at;exact(Bounded chosen eq_refl).
 - unfold step;rewrite Eligible;reflexivity.
Qed.
Theorem eligible_fresh index current target chosen:
 chosen<List.length target->eligible index current target(Some chosen)=true->nth_error target chosen=Some None.
Proof.
 intros Bound Active;unfold eligible in Active;apply andb_true_iff in Active;destruct Active as[Conditions Empty].
 destruct(nth_error target chosen)as[slot|]eqn:Found.
 - rewrite(nth_error_nth target chosen None Found)in Empty;destruct slot;[discriminate|reflexivity].
 - apply nth_error_None in Found;lia.
Qed.
Theorem step_length index current found target stack:
 List.length(fst(step index current found target stack))=List.length target.
Proof.
 destruct found;cbn[step];[destruct(eligible index current target(Some n))|];cbn[fst];try reflexivity;apply SourceHoistWalk.mark_length.
Qed.
Theorem step_stack index current found target stack:
 (forall chosen,found=Some chosen->chosen<List.length target)->
 SourceHoistStackBounds.Marked target stack->NoDup stack->
 SourceHoistStackBounds.Marked(fst(step index current found target stack))(snd(step index current found target stack))/\
 NoDup(snd(step index current found target stack)).
Proof.
 intros Bound Marks Distinct;destruct found as[chosen|];[|exact(conj Marks Distinct)].
 cbn[step];destruct(eligible index current target(Some chosen))eqn:Active;cbn[fst snd];[|exact(conj Marks Distinct)].
 apply SourceHoistStackBounds.push;[exact Marks|exact Distinct|apply eligible_fresh with(index:=index)(current:=current);[exact(Bound chosen eq_refl)|exact Active]].
Qed.
Theorem notes_length lookup index current names target stack:
 List.length(fst(notes lookup index current names target stack))=List.length target.
Proof.
 revert target stack;induction names;intros target stack;cbn[notes];[reflexivity|].
 rewrite IHnames;apply step_length.
Qed.
Theorem notes_stack lookup index current names size:
 SourceHoistIndex.Bounded size lookup->forall target stack,
 List.length target=size->SourceHoistStackBounds.Marked target stack->NoDup stack->
 SourceHoistStackBounds.Marked(fst(notes lookup index current names target stack))(snd(notes lookup index current names target stack))/\
 NoDup(snd(notes lookup index current names target stack)).
Proof.
 intro Bounded;induction names;intros target stack Length Marks Distinct;cbn[notes];[exact(conj Marks Distinct)|].
 destruct(step_stack index current(SourceHoistIndex.get lookup a)target stack
   ltac:(intros chosen Found;rewrite Length;exact(Bounded a chosen Found))Marks Distinct)as[NextMarks NextDistinct].
 apply IHnames;[rewrite step_length;exact Length|exact NextMarks|exact NextDistinct].
Qed.
End SourceHoistNoteFold.
Print Assumptions SourceHoistNoteFold.idempotent.
Print Assumptions SourceHoistNoteFold.notes_stack.
