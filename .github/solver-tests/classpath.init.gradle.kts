// Adds the task solverTestClasspath: compiles the tests and writes their class path to build/solver-tests/classpath.txt.
gradle.rootProject {
    afterEvaluate {
        val classpath = extensions.getByType(org.gradle.api.tasks.SourceSetContainer::class.java)
            .getByName("test").runtimeClasspath
        val file = layout.buildDirectory.file("solver-tests/classpath.txt")
        tasks.register("solverTestClasspath") {
            dependsOn(classpath)
            outputs.file(file)
            outputs.upToDateWhen { false }
            doLast { file.get().asFile.writeText(classpath.asPath) }
        }
    }
}
