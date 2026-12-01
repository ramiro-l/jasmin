	.att_syntax
	.text
	.p2align	5
	.global	run_multiply
	.type	run_multiply, %function
run_multiply:
	movq	%rsp, %rax
	leaq	-24(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rbp, (%rsp)
	movq	%rbx, 8(%rsp)
	movq	%rax, 16(%rsp)
	movq	%rdi, %rbx
	movq	%rsi, %rbp
	movq	$0, %rdi
	jmp 	.Lrun_multiply$1
.Lrun_multiply$2:
	movq	%rbp, %rsi
	call	add
	movq	%rax, %rdi
	decq	%rbx
.Lrun_multiply$1:
	cmpq	$0, %rbx
	jnbe	.Lrun_multiply$2
	movq	%rdi, %rax
	movq	(%rsp), %rbp
	movq	8(%rsp), %rbx
	movq	16(%rsp), %rsp
	ret
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
