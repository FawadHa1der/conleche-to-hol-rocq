(** Nonempty.rec is used only at its accepted Prop motive. An existential
    truth value yields inhabitation, then the existing primitive metatheory
    selector constructs Classical.choice at every universe. *)
From ConLeche Require Import Primitive SetTheory.
Unset Implicit Arguments.
Module SourceChoiceValues.
Section Values.
Context{V:Type} `{ST:SetTheory V}.
Variable(M:Primitive.Meta V).
Variables(nonempty intro recursor:V)(u:nat).
Definition introType:=piV(typeU u)(fun A=>piV A(fun _=>app nonempty A)).
Definition minorType A motive:=piV A(fun a=>app motive(app(app intro A)a)).
Definition recursorType:=piV(typeU u)(fun A=>
  piV(piV(app nonempty A)(fun _=>typeU 0))(fun motive=>
    piV(minorType A motive)(fun _=>piV(app nonempty A)(fun h=>app motive h)))).
Definition choiceType:=piV(typeU u)(fun A=>piV(app nonempty A)(fun _=>A)).
Definition choose A:=Primitive.select M(fun x=>x ∈ˢ A).
Definition choiceValue:=lamV(typeU u)(fun A=>lamV(app nonempty A)(fun _=>choose A)).
Hypothesis intro_typed:intro ∈ˢ introType.
Hypothesis recursor_typed:recursor ∈ˢ recursorType.
Lemma intro_member : forall A a,A ∈ˢ typeU u ->a ∈ˢ A ->app(app intro A)a ∈ˢ app nonempty A.
Proof.
  intros A a hA ha;unfold introType in intro_typed;exact(app_mem_piV(app_mem_piV intro_typed hA)ha).
Qed.
Theorem inhabited : forall A h,A ∈ˢ typeU u ->h ∈ˢ app nonempty A ->exists a,a ∈ˢ A.
Proof.
  intros A h hA hh.
  set(motive:=lamV(app nonempty A)(fun _=>truthVal(exists a,a ∈ˢ A))).
  assert(hm:motive ∈ˢ piV(app nonempty A)(fun _=>typeU 0)).
  { apply lamV_mem;[intros;apply truthVal_mem_univ_zero|intros;apply IsTy_typeU]. }
  set(minor:=lamV A(fun _=>pt)).
  assert(hminor:minor ∈ˢ minorType A motive).
  { unfold minor,minorType;apply lamV_mem;intros a ha;unfold motive;
      rewrite(@app_lamV V ST _ _ _ (intro_member A a hA ha)).
    - apply pt_mem_truthVal;exists a;exact ha.
    - left;apply truthVal_mem_univ_zero. }
  unfold recursorType in recursor_typed.
  pose proof(app_mem_piV(app_mem_piV(app_mem_piV(app_mem_piV recursor_typed hA)hm)hminor)hh)as ht.
  unfold motive in ht;rewrite(@app_lamV V ST _ _ _ hh)in ht;exact(of_mem_truthVal ht).
Qed.
Theorem choice_member : choiceValue ∈ˢ choiceType.
Proof.
  unfold choiceValue,choiceType;apply lamV_mem;[intros A hA|intros;apply IsTy_piV].
  apply lamV_mem;intros h hh.
  - unfold choose;apply Primitive.select_spec;exact(inhabited A h hA hh).
  - exact(IsTy_of_mem_typeU hA).
Qed.
End Values.
End SourceChoiceValues.
Print Assumptions SourceChoiceValues.choice_member.
