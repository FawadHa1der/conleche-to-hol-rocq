(** Every continuing declaration iteration advances the actual word cursor.
    All readers except slot_nat enforce this in the emitted template itself. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontDeclRead
 AguaLFrontDeclFields AguaLFrontDeclIteration AguaLFrontMemberPosition AguaLFrontMemberTotal.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclCode AguaLFrontDeclRead
 AguaLFrontDeclFields AguaLFrontDeclIteration AguaLFrontMemberPosition AguaLFrontMemberTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclProgress.
Definition DeclSlotProgress (read:DeclReader->mem->word->word->DeclReadout) fields m:=forall f position start,In f fields->
 declReaderProgress(declReader f)=false->
 eqb(readEnd(read(declReader f)m position start))(W 0)=false->
 U position<U(readEnd(read(declReader f)m position start)).
Local Opaque word byte U W B UB add eqb evalBin.
Lemma decl_read_normal r bit v s last:
 (declReaderProgress r=false->eqb(readEnd v)(W 0)=false->U(locals s 4%nat)<U(readEnd v))->
 declReadModel r bit v s=(Normal,last)->U(locals s 4%nat)<U(locals last 7%nat).
Proof.
 intros Slot;unfold declReadModel,declReadState,declReadRejected;
 destruct r;cbn[declReaderSlots declReadValues declReaderProgress setLocs setLoc locals Nat.eqb]in *.
 all:repeat match goal with|-context[if ?test then _ else _]=>destruct test eqn:? end;
 intro Model;try discriminate;inversion Model;subst;cbn[setLoc locals Nat.eqb].
 all:first[apply Slot;[reflexivity|assumption]|apply Z.leb_gt;assumption].
Qed.
Theorem decl_fields_normal read fields s last:
 DeclSlotProgress read fields(heap s)->declFieldsModel read fields s=(Normal,last)->
 U(locals s 4%nat)<U(locals last 7%nat).
Proof.
 induction fields as[|f rest IH];intros Slot Model;[discriminate|].
 cbn[declFieldsModel]in Model;destruct(eqb(locals s 5%nat)(W(declKey f))).
 - unfold declFieldModel in Model;destruct(negb(eqb(evalBin BAnd(locals s 2%nat)(W(declBit f)))(W 0)));[discriminate|].
   eapply decl_read_normal;[|exact Model];intros Kind Nonzero;apply(Slot f(locals s 4%nat)(locals s 6%nat));auto;now left.
 - apply IH;[|exact Model];intros g position start Member;apply Slot;now right.
Qed.
Lemma decl_member_first s:locals(declMemberState s)3%nat=
 hd(W 0)(AguaLFrontMemberTotal.nextMemberValue(heap s)(locals s 0%nat)(locals s 1%nat)).
Proof. reflexivity. Qed.
Lemma decl_member_position s:locals(declMemberState s)4%nat=
 hd(W 0)(tl(AguaLFrontMemberTotal.nextMemberValue(heap s)(locals s 0%nat)(locals s 1%nat))).
Proof. reflexivity. Qed.
Theorem decl_iteration_progress read fields required s last:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->DeclSlotProgress read fields(heap s)->
 declIterationModel read fields required s=(Normal,last)->U(locals s 0%nat)<U(locals last 0%nat).
Proof.
 intros Size Slot;unfold declIterationModel,declAfterModel.
 destruct(eqb(locals(declMemberState s)3%nat)(W 0))eqn:Good;[discriminate|].
 destruct(eqb(locals(declMemberState s)3%nat)(W 1));[discriminate|].
 unfold declContinueModel;destruct(declFieldsModel read fields(declMemberState s))as[q next]eqn:Fields;
 destruct q;intro Model;try discriminate;inversion Model;subst last.
 pose proof(decl_fields_normal read fields(declMemberState s)next ltac:(rewrite decl_member_heap;exact Slot)Fields)as Progress.
 rewrite decl_member_first in Good;apply eqb_false in Good.
 pose proof(member_value_located(heap s)(locals s 0%nat)(locals s 1%nat)Size Good)as Position.
 rewrite decl_member_position in Progress;cbn[declNext setLoc locals Nat.eqb];lia.
Qed.
End AguaLFrontDeclProgress.
Print Assumptions AguaLFrontDeclProgress.decl_iteration_progress.
