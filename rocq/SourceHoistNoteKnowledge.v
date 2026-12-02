(** Ordered dependency notes mark exactly the resolved eligible positions.
    This characterization retains the actual order but depends only on
    reference membership, allowing repeated physical names and handles. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistWalk SourceHoistNoteFold
 SourceHoistKnowledge SourceHoistClosureReady.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistNoteKnowledge.
Import SourceHoistKnowledge.
Definition Pick index current(found:option nat)position:=found=Some position/\index<position/\position<>current.
Definition Introduced lookup index current names position:=exists name,
 In name names/\Pick index current(SourceHoistIndex.get lookup name)position.
Lemma eligible_pick index current target chosen:
 SourceHoistNoteFold.eligible index current target(Some chosen)=true->Pick index current(Some chosen)chosen.
Proof.
 intro Active;unfold SourceHoistNoteFold.eligible in Active;apply andb_true_iff in Active;destruct Active as[Conditions Empty].
 apply andb_true_iff in Conditions;destruct Conditions as[Later Different].
 apply Nat.ltb_lt in Later;apply negb_true_iff in Different;apply Nat.eqb_neq in Different.
 split;[reflexivity|split;assumption].
Qed.
Theorem step index current found target stack position:
 (forall chosen,found=Some chosen->chosen<List.length target)->
 Known(fst(SourceHoistNoteFold.step index current found target stack))position<->
 Known target position\/Pick index current found position.
Proof.
 intro Bounded;destruct found as[chosen|].
 - unfold SourceHoistNoteFold.step;destruct(SourceHoistNoteFold.eligible index current target(Some chosen))eqn:Active;cbn[fst].
   + split.
     * intro Marked;destruct(SourceHoistClosureReady.mark_cases target chosen index position Marked)as[Same|Old];[subst position;right;exact(eligible_pick index current target chosen Active)|left;exact Old].
     * intros[Old|[Same Conditions]];[apply mark_keeps;exact Old|inversion Same;subst position;apply mark_here;exact(Bounded chosen eq_refl)].
   + split;[intro Old;left;exact Old|intros[Old|[Same[Later Different]]];[exact Old|]].
     inversion Same;subst position;destruct(nth chosen target None)as[prior|]eqn:Read.
     * exists prior;apply nth_known;exact Read.
     * unfold SourceHoistNoteFold.eligible in Active;rewrite Read in Active.
       assert(LaterBool:(index<?chosen)=true)by(apply Nat.ltb_lt;exact Later).
       assert(DifferentBool:Nat.eqb chosen current=false)by(apply Nat.eqb_neq;exact Different).
       rewrite LaterBool,DifferentBool in Active;discriminate.
 - cbn[SourceHoistNoteFold.step fst];split;[intro Old;left;exact Old|intros[Old|[Impossible Conditions]];[exact Old|discriminate]].
Qed.
Lemma introduced_cons lookup index current name names position:
 Introduced lookup index current(name::names)position<->
 Pick index current(SourceHoistIndex.get lookup name)position\/Introduced lookup index current names position.
Proof.
 split.
 - intros[key[[Same|Member]Chosen]].
   + subst key;left;exact Chosen.
   + right;exists key;split;assumption.
 - intros[Chosen|[key[Member Chosen]]].
   + exists name;split;[left;reflexivity|exact Chosen].
   + exists key;split;[right;exact Member|exact Chosen].
Qed.
Theorem notes lookup index current names size:
 SourceHoistIndex.Bounded size lookup->forall target stack,
 List.length target=size->forall position,
 Known(fst(SourceHoistNoteFold.notes lookup index current names target stack))position<->
 Known target position\/Introduced lookup index current names position.
Proof.
 intro Bounded;induction names as[|name names IH];intros target stack Length position;cbn[SourceHoistNoteFold.notes fst].
 - split;[intro Old;left;exact Old|intros[Old|[key[Empty Chosen]]];[exact Old|contradiction]].
 - rewrite(IH _ _ ltac:(rewrite SourceHoistNoteFold.step_length;exact Length)position).
   rewrite(step index current(SourceHoistIndex.get lookup name)target stack position
    ltac:(intros chosen Found;rewrite Length;exact(Bounded name chosen Found))).
   rewrite introduced_cons;tauto.
Qed.
End SourceHoistNoteKnowledge.
Print Assumptions SourceHoistNoteKnowledge.notes.
