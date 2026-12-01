	.att_syntax
	.text
	.p2align	5
	.global	run_add
	.type	run_add, %function
run_add:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add
	movq	(%rsp), %rsp
	ret
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
