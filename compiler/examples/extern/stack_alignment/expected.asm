	.att_syntax
	.text
	.p2align	5
	.global	run
	.type	run, %function
run:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	stack_probe
	movq	(%rsp), %rsp
	ret
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
