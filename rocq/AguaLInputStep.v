(** Every original statement, nested loop and recursive call simulates the
    actual ROM-specialized statement on its concrete input projection. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLInputSpecialization AguaLInputView AguaLInputEvaluation AguaLInputCalls AguaLInputInvoke.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLInputSpecialization AguaLInputView AguaLInputEvaluation AguaLInputCalls AguaLInputInvoke.
Unset Implicit Arguments.
Module AguaLInputStep.
Theorem input_step input data rename names source target original actual:
 InputClosed input data rename names source target->InputSound input data rename names original actual->
 InputSound input data rename names(step source original)(step target actual).
Proof.
 intros Closed Sound command;induction command as[|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
  |es|xs name args|e|g e|a tier i e|dest di src si n|dest di src si n|x src i e classes|a tier i e];
 intros s signal final Safe Run;cbn[inputCommandSafe]in Safe;cbn[specializeStmt step]in Run;cbn[step];
 try rewrite !input_expression;try rewrite !input_condition;try rewrite !input_arguments;try rewrite !input_array.
 - injection Run as Signal Final;subst signal final;reflexivity.
 - destruct(bind_ok Run)as[v[Value Result]];rewrite Value;cbn[bind];injection Result as Signal Final;subst signal final;reflexivity.
 - discriminate.
 - destruct(bind_ok Run)as[j[Index Rest]];destruct(bind_ok Rest)as[v[Value Result]].
   rewrite Index;cbn[bind];rewrite Value;cbn[bind].
   change(words(heap(inputState input data s))(tier0 a))with(words(heap s)(tier0 a)).
   destruct(bound j(words(heap s)(tier0 a)));[|discriminate].
   injection Result as Signal Final;subst signal final;reflexivity.
 - apply andb_true_iff in Safe as[C D];destruct(bind_ok Run)as[[sig middle][First Rest]].
   rewrite(IHc s sig middle C First);cbn[bind];destruct sig.
   + exact(IHd middle signal final D Rest).
   + injection Rest as Signal Final;subst signal final;reflexivity.
   + injection Rest as Signal Final;subst signal final;reflexivity.
 - apply andb_true_iff in Safe as[C D];destruct(bind_ok Run)as[value[Condition Branch]].
   rewrite Condition;cbn[bind];destruct value;[exact(IHc s signal final C Branch)|exact(IHd s signal final D Branch)].
 - destruct(bind_ok Run)as[value[Condition Branch]];rewrite Condition;cbn[bind];destruct value.
   + destruct(bind_ok Branch)as[[sig middle][Body Rest]];rewrite(IHc s sig middle Safe Body);cbn[bind];destruct sig.
     * exact(Sound(While b c)middle signal final Safe Rest).
     * injection Rest as Signal Final;subst signal final;reflexivity.
     * injection Rest as Signal Final;subst signal final;reflexivity.
   + injection Branch as Signal Final;subst signal final;reflexivity.
 - injection Run as Signal Final;subst signal final;reflexivity.
 - destruct(bind_ok Run)as[values[Values Result]];rewrite Values;cbn[bind];injection Result as Signal Final;subst signal final;reflexivity.
 - destruct(bind_ok Run)as[values[Arguments Rest]];destruct(bind_ok Rest)as[[returned after][Call Result]].
   rewrite Arguments;cbn[bind].
   rewrite(input_invoke input data rename names source target original actual name values s returned after Closed Sound(input_allowed_member names name Safe)Call).
   cbn[bind];injection Result as Signal Final;subst signal final;rewrite input_locals;reflexivity.
 - destruct(bind_ok Run)as[value[Value Impossible]];discriminate.
 - destruct(bind_ok Run)as[value[Value Result]];rewrite Value;cbn[bind];injection Result as Signal Final;subst signal final;reflexivity.
 - destruct(bind_ok Run)as[u[Tier Rest0]];destruct(bind_ok Rest0)as[j[Index Rest1]];destruct(bind_ok Rest1)as[value[Value Result]].
   rewrite Tier;cbn[bind];rewrite Index;cbn[bind];rewrite Value;cbn[bind].
   change(words(heap(inputState input data s))(tierA a u))with(words(heap s)(tierA a u)).
   destruct(bound j(words(heap s)(tierA a u)));[|discriminate].
   injection Result as Signal Final;subst signal final;reflexivity.
 - destruct(bind_ok Run)as[d[Dest Rest0]];destruct(bind_ok Rest0)as[index[Index Rest1]];
   destruct(bind_ok Rest1)as[a[Source Rest2]];destruct(bind_ok Rest2)as[start[Start Rest3]];destruct(bind_ok Rest3)as[count[Count Result]].
   rewrite Dest;cbn[bind];rewrite Index;cbn[bind];rewrite Source;cbn[bind];rewrite Start;cbn[bind];rewrite Count;cbn[bind].
   change(words(heap(inputState input data s)))with(words(heap s)).
   destruct(blockBound index count(words(heap s)d)&&blockBound start count(words(heap s)a));[|discriminate].
   injection Result as Signal Final;subst signal final;change(heap(inputState input data s))with(inputMemory input data(heap s));rewrite <-input_bulk_words;reflexivity.
 - destruct(bind_ok Run)as[d[Dest Rest0]];destruct(bind_ok Rest0)as[index[Index Rest1]];
   destruct(bind_ok Rest1)as[start[Start Rest2]];destruct(bind_ok Rest2)as[count[Count Result]].
   rewrite Dest;cbn[bind];rewrite Index;cbn[bind];rewrite Start;cbn[bind];rewrite Count;cbn[bind].
   change(words(heap(inputState input data s)))with(words(heap s)).
   change(src8(heap(inputState input data s))src)with(src8(inputMemory input data(heap s))src);rewrite input_source.
   destruct(blockBound index count(words(heap s)d)&&blockBound start count(src8(heap s)(specializeBytes input data src)));[|discriminate].
   injection Result as Signal Final;subst signal final;change(heap(inputState input data s))with(inputMemory input data(heap s));rewrite <-input_bulk_bytes;reflexivity.
 - destruct(bind_ok Run)as[start[Index Rest]];destruct(bind_ok Rest)as[ending[End Result]].
   rewrite Index;cbn[bind];rewrite End;cbn[bind].
   change(src8(heap(inputState input data s))src)with(src8(inputMemory input data(heap s))src);rewrite input_source.
   destruct((U start<=?U ending)%Z&&(U ending<=?Z.of_nat(List.length(src8(heap s)(specializeBytes input data src))))%Z);[|discriminate].
   injection Result as Signal Final;subst signal final;reflexivity.
 - destruct(bind_ok Run)as[u[Tier Rest0]];destruct(bind_ok Rest0)as[j[Index Rest1]];destruct(bind_ok Rest1)as[value[Value Result]].
   rewrite Tier;cbn[bind];rewrite Index;cbn[bind];rewrite Value;cbn[bind].
   change(words(heap(inputState input data s))(tierA a u))with(words(heap s)(tierA a u)).
   destruct((U j/2<?Z.of_nat(List.length(words(heap s)(tierA a u))))%Z);[|discriminate].
   injection Result as Signal Final;subst signal final;reflexivity.
Qed.
End AguaLInputStep.
Print Assumptions AguaLInputStep.input_step.
