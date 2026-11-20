(** The parser-failure output phase never yields an accepted input status,
    even through the source run/main exception and flush/drain wrapper. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceParseOutput ExportDiagnosticRender SourceProcessEffects
 SourceProcessTraceFacts SourceProcessRun SourceProcessMain SourceProcessAcceptance.
Import ListNotations SourceProcessEffects SourceProcessTraceFacts.
Unset Implicit Arguments.
Module SourceParseProcess.
Module D:=ExportDiagnosticRender.
Definition output file mode diagnostic:Program nat:=bind(request GetStderr)(fun _=>
 bind(request(WriteStderr(SourceParseOutput.stderr file mode diagnostic)))(fun _=>Return(SourceParseOutput.code(D.class diagnostic)))).
Definition outputTrace file mode diagnostic:Trace:=[(GetStderr,inr tt);(WriteStderr(SourceParseOutput.stderr file mode diagnostic),inr tt)].
Theorem no_exit file mode diagnostic:NoExit(output file mode diagnostic).
Proof. unfold output;apply no_exit_bind;[apply no_exit_request|intro;apply no_exit_bind;[apply no_exit_request|intro;exact I]]. Qed.
Theorem normal file mode diagnostic trace code:Runs(output file mode diagnostic)trace(Normal code)->
 code=SourceParseOutput.code(D.class diagnostic) /\ trace=outputTrace file mode diagnostic.
Proof.
 intro Run;destruct(base_request_bind_inv nat GetStderr _ trace(Normal code)eq_refl Run)as[rest[Prefix Next]].
 destruct(request_bind_inv nat(WriteStderr(SourceParseOutput.stderr file mode diagnostic))_ rest(Normal code)Next)as[[last[Suffix Done]]|[e[_ Bad]]];[|discriminate].
 inversion Done;subst;split;reflexivity.
Qed.
Theorem writes file mode diagnostic:Runs(output file mode diagnostic)(outputTrace file mode diagnostic)(Normal(SourceParseOutput.code(D.class diagnostic))).
Proof. unfold output,outputTrace;cbn[request bind];repeat constructor. Qed.
Theorem cannot_accept file mode diagnostic trace:
 ~Runs(SourceProcessMain.main(output file mode diagnostic))trace(Halted 0).
Proof.
 intro Run;destruct(SourceProcessAcceptance.accepted(output file mode diagnostic)trace(no_exit file mode diagnostic)
 ltac:(intros t c Body;pose proof(normal file mode diagnostic t c Body)as[Equal _];rewrite Equal;apply SourceParseOutput.code_range)Run)
 as[bodyTrace[reply[Body _]]].
 destruct(normal file mode diagnostic bodyTrace 0 Body)as[Equal _];apply(SourceParseOutput.nonzero(D.class diagnostic));symmetry;exact Equal.
Qed.
End SourceParseProcess.
Print Assumptions SourceParseProcess.cannot_accept.
