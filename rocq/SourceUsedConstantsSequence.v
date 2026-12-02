(** Exact dependency membership is preserved across multiple expressions
    sharing the source traversal's structural visited set. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceUsedConstants SourceUsedConstantsReferences SourceUsedConstantsCoverage SourceUsedConstantsSoundness.
Import ListNotations SourceUsedConstants SourceUsedConstantsReferences.
Unset Implicit Arguments.
Module SourceUsedConstantsSequence.
Definition visitMany st expressions:=fold_left visit expressions st.
Definition referencesMany expressions:=concat(map references expressions).
Theorem append st first rest:visitMany st(first++rest)=visitMany(visitMany st first)rest.
Proof. unfold visitMany;apply fold_left_app. Qed.
Theorem semantics expressions:forall seen names,
 Finished[]seen names->
 Finished[](fst(visitMany(seen,names)expressions))(snd(visitMany(seen,names)expressions))/\
 (forall name,In name(snd(visitMany(seen,names)expressions))<->In name names\/In name(referencesMany expressions)).
Proof.
 induction expressions as[|e rest IH];intros seen names Ready.
 - split;[exact Ready|intro name;cbn[visitMany referencesMany fold_left concat map fst snd In];tauto].
 - destruct(SourceUsedConstantsCoverage.complete e[]seen names ltac:(intros parent Member;contradiction)Ready)as[Done Cover].
   pose proof(accumulator e seen names)as Grow.
   pose proof(SourceUsedConstantsSoundness.sound e seen names)as Sound.
   change(Finished[](fst(visitMany(go seen names e)rest))(snd(visitMany(go seen names e)rest))/\
     (forall name,In name(snd(visitMany(go seen names e)rest))<->In name names\/In name(referencesMany(e::rest)))).
   destruct(go seen names e)as[nextSeen nextNames]eqn:Run;cbn[fst snd]in Done,Cover,Grow,Sound.
   destruct(IH nextSeen nextNames Done)as[Final Meaning];split;[exact Final|intro name].
   change(In name(snd(visitMany(nextSeen,nextNames)rest))<->In name names\/In name(references e++referencesMany rest)).
   rewrite Meaning,in_app_iff;split.
   + intros[Current|Later];[destruct(Sound name Current)as[Original|Here];tauto|tauto].
   + intros[Original|[Here|Later]];[left;apply Grow;exact Original|left;apply Cover;exact Here|right;exact Later].
Qed.
Theorem from_empty expressions name:
 In name(snd(visitMany([],[])expressions))<->In name(referencesMany expressions).
Proof.
 destruct(semantics expressions[][]ltac:(intros e Member;contradiction))as[Done Meaning].
 rewrite Meaning;cbn;tauto.
Qed.
End SourceUsedConstantsSequence.
Print Assumptions SourceUsedConstantsSequence.from_empty.
