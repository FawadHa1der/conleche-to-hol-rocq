(** The fully instantiated serial CLI lane. Selection returns None for a
    parallel request: this is an explicit proof boundary, never a runtime
    verdict. Help and usage remain available independently of worker count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceCliArgs SourceCliArgsFacts SourceCliUsage SourceCliDispatchIO SourceSerialCheckMainIO
 SourceIOMain SourceIOEffects SourceIOTraceFacts.
Import ListNotations SourceIOEffects SourceIOTraceFacts.
Unset Implicit Arguments.
Module SourceCliSerialIO.
Module A:=SourceCliArgs.
Local Opaque SourceSerialCheckMainIO.run A.dispatch SourceCliUsage.line SourceCliDispatchIO.body.
Definition callback pins:SourceCliDispatchIO.CheckMain:=fun path mode stride jobs noMark=>
 SourceSerialCheckMainIO.run mode pins path stride noMark.
Definition body pins argv hardware:=SourceCliDispatchIO.body(callback pins)argv hardware.
Definition inScope argv hardware:=match A.dispatch argv hardware with
 |A.Check _ _ _ jobs _=>jobs<=?1|_=>true end.
Definition select pins argv hardware:=if inScope argv hardware then Some(body pins argv hardware)else None.
Theorem selected pins argv hardware program:select pins argv hardware=Some program->
 program=body pins argv hardware /\ inScope argv hardware=true.
Proof. unfold select;destruct(inScope argv hardware);intro Equal;[inversion Equal;split;reflexivity|discriminate]. Qed.
Theorem no_exit pins argv hardware:NoExit(body pins argv hardware).
Proof. apply SourceCliDispatchIO.no_exit;intros;apply SourceSerialCheckMainIO.no_exit. Qed.
Theorem code_range pins argv hardware events code:Runs(body pins argv hardware)events(Normal code)->code<4.
Proof.
 intro Run.
 assert(Bounded:forall file mode stride jobs mark trace value,
   Runs(callback pins file mode stride jobs mark)trace(Normal value)->value<4).
 { intros file mode stride jobs mark trace value Checked.
   exact(SourceSerialCheckMainIO.code_range mode pins file stride mark trace value Checked). }
 exact(SourceCliDispatchIO.code_range(callback pins)argv hardware Bounded events code Run).
Qed.
Theorem accepted pins argv hardware program events:
 select pins argv hardware=Some program->Runs(SourceIOMain.main program)events(Halted 0)->
 A.dispatch argv hardware=A.Help \/ exists file mode stride mark bodyTrace reply,
 A.dispatch argv hardware=A.Check file mode stride 1 mark /\
 events=SourceIOMain.trace bodyTrace reply /\
 Runs(SourceSerialCheckMainIO.run mode pins file stride mark)bodyTrace(Normal 0).
Proof.
 intros Selected Run;destruct(selected pins argv hardware program Selected)as[Program Scope];subst program.
 assert(Bounded:forall trace code,Runs(body pins argv hardware)trace(Normal code)->code<256).
 { intros trace code Checked;pose proof(code_range pins argv hardware trace code Checked);lia. }
 destruct(SourceIOMain.accepted _ events(no_exit pins argv hardware)Bounded Run)as[bodyTrace[reply[Body Events]]].
 destruct(SourceCliDispatchIO.zero(callback pins)argv hardware bodyTrace Body)as[Help|[file[mode[stride[jobs[mark[Dispatch Checked]]]]]]];
 [left;exact Help|].
 pose proof(SourceCliArgsFacts.dispatch_workers argv hardware file mode stride jobs mark Dispatch)as Positive.
 unfold inScope in Scope;rewrite Dispatch in Scope;apply Nat.leb_le in Scope;assert(jobs=1)by lia;subst jobs.
 right;exists file,mode,stride,mark,bodyTrace,reply;repeat split;assumption.
Qed.
End SourceCliSerialIO.
Print Assumptions SourceCliSerialIO.accepted.
